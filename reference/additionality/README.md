# A plain program for the forest maps and for expected against seen loss

It follows the words of `experiments/coverage/additionality/rule_1.md` and `rule_2.md` and nothing else. It is a test for other programs and proves nothing. All numbers are whole numbers or fractions, or pairs of bounds.

- `rule_1.py`: `maps` (program A) with `new_grid` (section 3), `states_that_count` and `changes` (4), `distances` (5) and `threshold` (6); `classes` (program B, 7); `slope` (program C, 8).
- `rule_2.py`: `compare` with `cells` (3), `residuals` (4), `code` (5) and `district` (6).
- `examples.py`: every worked example, the numbers for checks inside the text, and checks of the bounds. All 90 lines agree, one of them with a wider margin (see the contradictions).
- `made_up.py SEED [COUNT] [FILE]`: made-up inputs, with counts of what they reach. 1,500 cases for each program take about 10 seconds. FILE gets one case in a line, with its answer.

Run with `.tools/venv/bin/python`. Only the standard library is used. A refusal is the exception `Refused`, with a reason such as `A5 s1`: the program, the number in section 9 (for rule 2 the number in section 7), and the input.

## Where the words left room

In the order of how much they can change an answer. The numbers of sections are those of the rules.

1. **Is the land beyond the map an edge of the forest?** (rule 1, section 5, `border` = 1). The words take "all edge pixels of the whole new grid". Read: beyond the grid there is no edge. But a last row or column without a source is on the grid, has `inside` 0, and is an edge. So a district that fills its map gets an edge in the south and the east if the size is not a multiple of 25 m, and never in the north and the west. Example: 2 by 2 pixels, all forest and all inside. With 30 m the distances are 50 25 0 / 25 25 0 / 0 0 0 and the threshold is 37. With 25 m all are -1 and the answer is *no edge*. A map with a margin outside the district does not have this.
2. **Pixels without forest at the start, in the residual of a cell** (rule 2, section 4). A pixel counts by its `loss` and `density` alone. Section 6 asks for `start` = 1 as well. Read as written: `start` is not looked at in section 4. So a density on a pixel that was no forest is in the cell and not in the district, and the sums of the cells need not fit those of the district.
3. **`V` when `top` is given and no pixel with `use` = 1 has a known risk** (rule 1, section 7). "Let `V` be `top`", but the result is "0 if no pixel with `use` has a known risk". Read: 0, also with `top` 1,000. The other reading gives 1,000. No class changes.
4. **Which bounds decide `sure`** (rule 1, sections 3 and 8). "At most 10⁻⁶ mm apart" allows any narrower bounds, so `sure` depends on the program. This one has 40 decimal places, below 10⁻²⁷ mm and 10⁻³³ of a degree, and no made-up input was undecided. A program with bounds as wide as the rule allows will say `false` for some of these inputs. A comparison has to leave those out.
5. **"The smaller of the possible numbers" at the last line** (rule 1, section 3). If it is not decided whether a centre lies beyond the south or the east side, the possible numbers are `H - 1` and -1. Read: -1. If the number of rows is not decided, the smaller number of rows is taken, and the row left out can only be one without a source. By item 1 it can still be an edge.
6. **`sure` = `false` and the rest of program A.** Read: all other results are still given and follow from the numbers that were chosen. The limit of reason 7 uses the smaller size too.
7. **How fine a reason of a refusal is** (both rules). "Only the reason is given." Read: each input named in a line is a reason of its own, in the order of the line: `H` before `W`, `dx` before `dy`, `s1` before `s2`. The four sides of reason 3 are one reason. In rule 2 `H`, `W` and "too many pixels" are three.
8. **The order inside a reason** (rule 1, section 9). Program B: all risks are looked at before all `use`. Program C: the lengths of both lists before the sizes in either. The number of pixels of program B is the length of `risk`.
9. **`sure` of a pixel with a missing slope** (rule 1, section 8). Read: `true`.
10. **A `kind` that is neither word** (rule 1, section 2). It is not in the list of refusals. Here it is an error of the caller. `x0` and `y0` are not checked with `metres`.
11. **A number that is not whole, such as 1.0, or `true` for 1.** Read: out of range.
12. **`x0`** changes no result with `degrees`. It is only checked.
13. **Maps that do not fit each other** (rule 2), such as `loss` 1 with `start` 0, or `early` 1 with `first` 0. Read: accepted, as the text says that the program cannot see it.
14. **The size of the source** (rule 1). `H` and `W` allow 10¹² source pixels, and only the new grid has a limit. A program that has to hold the maps needs one.

## Contradictions between the words and their examples

- Rule 1, section 3: `north` at 30° is given as 3,658,789,324.85. It is 3,658,789,324.855007..., so .86 to the nearest hundredth. The other numbers in that line are to the nearest hundredth. A series without a logarithm gives the same value as the formula here (`examples.py`).
- Rule 1, section 7: `V`, as in item 3.
- Rule 2, section 6: "`error` is -1,000,000 when nothing was predicted". It is also -1,000,000 when very little was predicted: up to 312 mm² for one lost pixel. With 313 it is -999,999.

No worked example has another answer here than in the rule.

## How the bounds are known to hold

Each number is a pair of whole numbers over 10⁴⁰. Every operation rounds the lower one down and the upper one up. A root is the whole root, and one more for the upper bound. Four series are cut off, and what is left out is added on both sides:

- arctan(1/5) and arctan(1/239), for π by Machin's formula: the signs alternate and the terms fall, so it is less than the first term left out;
- sine and cosine: no derivative is above 1, so by Taylor it is at most the first term left out;
- artanh z = z + z³/3 + ..., with z below 0.09: it is at most the first term left out, times 1 / (1 - z²), and twice the term is taken.

The bounds are checked against 50 digits of π, the sine at 0°, ±30° and 90°, the squares of the tangent at 30°, 45° and 60°, and ln 2. The slope starts from a guess by a float, and both sides of the answer are then tested with the bounds.

## What the made-up inputs reach

All names that `made_up.py` lists, for the seeds 1, 2 and 3 with the usual count: every value of each argument, all states and changes, every refusal, inputs with two faults, and the limits. Among them: lines within 10⁻⁶ mm of a centre, slopes within 10⁻⁹ of a degree of a half step, sizes of exactly 99.9%, exactly half of the losses, figures that end in a half, a map of 1,000,000 rows, one 360° wide and one from 60° N to 60° S (the places only).

While it runs, it checks the distances, the classes and the nearest points a second time from the definition. It computes places and slopes a second time with bounds of about the allowed width, and they agree wherever both are sure.

**Not reached:**

- an answer that is not `sure` with the usual bounds;
- maps near the limit of 16,777,216 pixels. Program A has one with one pixel too many, and only the size of one with exactly the limit. For rule 2 a grid of 4,096 by 4,096 was run once by hand and is not in the folder;
- program B with more than 12 pixels, but for the refusal of 1,000,000,001, and program C with more than 5 rows or columns;
- a tie at the limit of a class. There is none: `2^j V^n = (2V - v)^n` needs `j = n`, which is the risk 0;
- cells of 10,000 ha that are full, and maps like real ones. Nothing here is compared with a real district;
- the claims about CoRE Stack, the method and pipeline D. They were not looked at.

## Can the examples fail?

31 mistakes were planted, one at a time, in a copy. The made-up inputs of seed 1 saw all 31, by a check or by another answer in the file. The examples saw 23. **The worked examples of the rules do not see these eight**, so another program can have them and still agree with every example:

- a centre on a line between two source *rows* taken to the north (example 2 has it for columns only);
- state 0 and not -1 for a new pixel without a source;
- a change from 0 to -1 taken as no change;
- losses outside the district counted for the threshold;
- a risk above `top` refused also where `use` is 0;
- a map with a wrong number of rows or columns refused with the reason for a wrong value;
- a cell of exactly 99.9% kept;
- cells numbered by `b` and then `a`.

The examples saw, among others: sphere for ellipsoid, distances rounded to the nearest metre, `border` ignored, -1 before 0 in *and*, more than the share needed, classes reversed, `V` from all pixels, half a slope at the edge, slope cut off, east and south exchanged, points to the north at a tie, a density of -2 that counts, the early loss before the later one, halves rounded down, no loss as an error of 0.
