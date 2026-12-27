# Water bodies, villages and census

Tables joined by key: the villages of each watershed, the people of a village and of a watershed, the employment works by region, year and category, and the census record of each water body. The rule in words is [rule.md](../../experiments/pipelines/C/rule.md). All of it is here, with every argument and every refusal, except appendix A, which the caller does.

```
villages/build.sh              # checks everything in 21 s, links the runner, runs the examples; needs Vox and z3
python3 villages/breaks.py     # 105 deliberate mistakes, and what rejects each
python3 villages/speed.py      # made-up tables of the real size and of the largest one
build/villages/villages < tables.txt
```

## Files

| File | What it holds |
|---|---|
| `keyed.ml` | Sums, counts and best lines by key, and the code that finds them for all keys in one pass |
| `tables.ml` | Definition: the tables, and `status`, the first check that fails |
| `figures.ml` | Definition: every figure of steps 1 to 12 |
| `results.ml` | Definition: the results of section 5, and `is_outcome` |
| `bounds.ml` | Laws: what the checks give for a line, and how large the figures can be |
| `columns.ml`, `people.ml`, `carry.ml`, `works.ml`, `water.ml` | The code, step by step |
| `whole.ml` | `run_in`, the code from the tables to the outcome |
| `format.ml` | Definition: which numbers of the input are which argument and table, which numbers each line of the output has, and `is_answer`, the whole contract |
| `reading.ml`, `writing.ml` | The code from the numbers to the tables, and from the outcome to the lines |
| `answer.ml` | `run`, the whole program from numbers to numbers |
| `totals.ml`, `people_laws.ml`, `works_laws.ml` | Laws of steps 5 and 7 |
| `again.ml` | Sums over the lines of a table and shares as inequalities, for the laws below |
| `people_meaning.ml`, `works_meaning.ml`, `water_meaning.ml` | Laws: what each figure of the results means on the lines of the tables |
| `status_meaning.ml` | Laws: the eight checks said once more, and what an outcome tells |
| `witness.ml` | An input that is proved to be accepted |
| `format_meaning.ml` | Laws: the format said once more, and the lengths of all results and lines |
| `one_outcome.ml` | Laws: two answers for the same input are equal |
| `shares_range.ml` | Laws: each share is -1, or from 0 to 10,000 |
| `run.ml` | Characters to numbers and back, and the names of the lines. Not proved |
| `edges.ml` | The 18 examples of the rule and the order of the refusals, as tables. Tests |
| `examples.py` | The same examples as text through the runner, by the names of the lines; what is a number; every table with 0 to 40 lines. Tests |

## What is proved

**One contract**, `Answer.run`: for any array of numbers, the answer `a` has `is_answer w a`. It is one of three.

- `Too_long`: there are more than 10^12 numbers.
- `Malformed`: the numbers are not 12 arguments and 11 tables with nothing after them.
- `Answered`: the tables that the numbers stand for, their outcome, and the lines of numbers to write.

The outcome is either `Refused s`, where `s` is the number of the first failing check, or `Accepted r`, where no check fails and each number in `r` is the one that the definition gives. A refusal has no place for a result, and its output is one line with one number. An accepted input has 36 lines.

The definitions state each figure from the input tables, without the arrays of the code. They are sums or best lines over a whole table. A region of a work, the home of a village and the lowest village of a work are defined by their number, as in the rule.

**Laws**, for accepted tables:

| Law | Says |
|---|---|
| `People_laws.people_kept` | with `carry` 0 or 2, for each village whose people are known: the rest is at least 0, and the rest and what each watershed got from the village add up to 100 times its people |
| `People_laws.nobody_lost` | the same for the results: people of all watersheds and all rests are 100 times the people of all villages, with -1 counted as 0 |
| `People_laws.none_left` | with `carry` 2 a village that takes part and has a home has no rest |
| `Works_laws.works_kept` | with `have` 1: the five numbers add up to all works, for watersheds and for villages; the totals of all regions add up to `counted`, for watersheds, and for villages with `shared` 0 |

**What each figure means.** These laws are about the results of an accepted input. They speak of the lines of the tables, with sums from the first line to the last and shares as inequalities, and not with the functions that define the figure. So they find a mistake that the definition and the code have in common.

| Figures | Law | Says |
|---|---|---|
| main village, home | `main_is`, `main_meets`, `home_is`, `home_meets` | it is the region of an overlap, and no other overlap is larger, or as large with a lower number; 0 only when there is none |
| open, double | `open_and_double` | area + double = overlaps + open, and one of the two is 0 |
| shares of overlaps, villages, watersheds and categories | `share_of_overlap`, `village_shares`, `watershed_people`, `category_share_is` | q × b ≤ 10,000 × a < (q + 1) × b, or -1 |
| counts of a village | `one_row`, `some_row`, `rows_added` | those of one row, and no other row has more people, or as many and comes before; or sums, missing when one is |
| people of a watershed, gaps | `watershed_people`, `by_area_is` | sums over its overlaps of what the counts and homes in the results give |
| rest | `rest_is` | rest + what the overlaps of the village gave = 100 × people |
| five numbers of works | `five_numbers` | each is the number of works that meet a condition on year, category and region |
| works by year and category | `cell_is` | the number of works, or of pairs, with this region, year and column |
| total, low | `total_is`, `low_is` | the sum of the cells; 1 exactly when the total is less than `least` |
| regions of a body | `regions_are` | the number of its pairs |
| body of a point | `choice_is`, `choice_meets` | a near body, and no near one is closer in size, or as close with a lower number; without an area and `noarea` 1, the only near one or 0 |
| point of a body | `kept_is`, `kept_meets` | a point that chose the body, and none that chose it comes before; 0 only when none chose it |

Every figure of the results has such a law. Three helpers are used by both sides: `floor`, for which `by_area_is` states the inequality, and `eighth` and `mod8`, which number the cells of a year. The author of the laws is also the author of the definition, so a sentence of the rule that was read wrongly can be wrong in both.

**What is refused.** `status_meaning.ml` writes the eight checks again without those of `tables.ml`. `never_refused`: an input that passes them gets its results. `refused`: a refusal `s` is from 1 to 8, check `s` fails and those before it pass. `results_mean`: an input that gets results passes all eight.

**The format.** `format.ml` states the order of arguments, columns and lines once. `format_meaning.ml` states it again in another way: `argument_at` and `begins` count through the input table by table, `number_at` gives the word for each column of each table, and `watershed_shown`, `village_shown`, `body_shown`, `list_shown`, `five_shown` and `region_shown` give the line and place of each result by its name in the record. `not_malformed`: numbers in this form are never called malformed.

**Lengths.** `results_lengths`: there is one result for each watershed, village, overlap, body and point. `output_lengths`: how many numbers each of the 36 lines has.

**One answer.** `one_answer`: two answers that meet the contract for the same numbers are equal, so the contract leaves nothing open. `village_small`, `watershed_small`, `overlap_small` and `category_small`: no share is above 10,000.

**It ends.** `Answer.look`, which finds the lengths, and `Answer.answer_in`, which does all the rest, are total: they end for all numbers and do not raise. Two functions are not total. `Answer.rooms` makes the arrays, and stops the program when there is no memory. `Answer.run` calls `look`, `rooms` and `answer_in`, in two lines. Vox does not reject a `run` that raises or never ends for some input. Only the tests with small tables look for that, up to 40 lines.

**Mistakes.** `breaks.py` makes 105, and each is rejected: 97 by Vox and 8 only by an example. Of the 8, four change what `Answer.run` or the calculation does for some lengths, so that it raises or never ends. Two swap names in `run.ml`, and two read characters that are no number.

40 mistakes are in the code alone and 11 in the definition alone. 54 are in both, and each of these is rejected by a law. For 15 of the 54, the proofs before the laws are changed too, so that they fit the mistake, and a law contradicts it. Two of the 15 are kept within a limit, so that the changed proofs hold: a sum with a missing count left out is missing when it is above 10^7. For 8 of the other 39 a proof of `bounds.ml` stops first. This shows that the proof does not fit the changed definition, which is weaker than a law that contradicts it.

`bounds.ml` has the ranges: people of a watershed are at most 10^13 in hundredths, an area from the capacity is the exact quotient, and the difference that stands for no area is larger than every other (`Bounds.difference_at`). The products of steps 4 and 10 are taken in numbers without a bound.

## What is not proved

- That the definition is what the rule means. The laws above say it a second time, and the examples in `edges.ml` are tests of it.
- That any order of the village rows or of the works gives the same results.
- That with `shared` 1 the entries of the table are at least `counted`.
- That there is enough memory for the arrays that `Answer.rooms` makes, and that `Answer.run` ends (see above).
- `run.ml`: which characters are which number, and the names of the lines. `examples.py` tests both. For each two names of lines about the same things, an example fails when they are swapped.
- The Vox compiler, Z3 and the primitives of its array library are trusted.

## Input

Whole numbers with white space between them. First 12 arguments: slack, parts, carry, first, last, unknown, shared, have, least, unit, noarea, keep. Then 11 tables, each its length and then its lines: watersheds (area); villages (area); village rows (village, people, literate, SC, ST); overlaps (watershed, village, area); works (watershed, year, category); works in villages (work, village); water bodies (area); bodies in watersheds (body, watershed); bodies in villages (body, village); census points (spread area, capacity, depth); points near bodies (point, body).

A number is a minus or nothing, and then digits, from -2^62 to 2^62 - 1. `0x10`, `1_000`, `+5`, `1.0` and larger numbers are no numbers.

For input that is not of this form, or has too few or too many numbers, or a length below 0, the program writes a message to standard error and nothing to standard output, and its exit code is 2.

## Output

The status. If it is 0, then one line for each result, in this order: its name and then its numbers.

| Names | Numbers |
|---|---|
| `main_village`, `open`, `double` | one for each watershed |
| `watershed_people`, `watershed_literate`, `watershed_sc`, `watershed_st`, `watershed_literate_share`, `watershed_sc_share`, `watershed_st_share`, `gaps` | one for each watershed; people in hundredths |
| `watershed_works` | watershed by watershed, then year by year, then categories 0 to 7 |
| `watershed_total` | one for each watershed |
| `watershed_category_shares` | watershed by watershed, then categories 0 to 7 |
| `low` | one for each watershed |
| `overlap_share` | one for each overlap |
| `home`, `village_people`, `village_literate`, `village_sc`, `village_st`, `village_literate_share`, `village_sc_share`, `village_st_share`, `village_both_share`, `rest` | one for each village |
| `village_works`, `village_total`, `village_category_shares` | as for watersheds |
| `watershed_numbers`, `village_numbers` | undated, other years, left out, outside, counted |
| `body_watersheds`, `body_villages`, `body_point` | one for each body |
| `point_body` | one for each point |

A result for an empty table is a line with only its name.

## How the words are read

- With `have` 0 the five numbers of works are -1 too: they are counts of part C.
- Works are refused when `have` is 0. A pair of a work and a village is then refused as well, because its work does not exist.
- In step 12, points without an area and `noarea` 1 have the same difference, 4 × 10^18, which is larger than any other. So the lowest number is taken among them.

## Library

Used as they are: `values`, `shares` with `rounding`, and `fill`.

| Block | Why it does not fit | Smallest change |
|---|---|---|
| `best` | the best line *of a key* needs a score that looks at the key first. Such a score is a function made from two other functions, and Vox does not see that two uses of it are the same. It also finds one best, where all keys are needed in one pass | an argument `takes : int -> bool` or a key and its value in `better` and `best`; and the pass in `keyed.ml` |
| `means` | a sum by key has the same problem, and one call for each region reads the whole table each time | the same |
| `ratios`, `rounding` | the product of three numbers over a divisor is a term of a sum, so it has to be a function. The blocks give a relation, and take the products from the caller | a function `floor a b d` with exact numbers, and a law that it `rounds` |
| `fill` | fits. The pass by key writes places in the order of the lines, for which `tabulate` is not made | the function `pass` |
| `spelled` | `list_end` refuses a list of more than 1,000,000 things. The rule gives such a table a status from 4 to 8, so it would be an error of the format where a status is due. And `word_is` has no written-out arrows in its type, so Vox does not see that `(word_is l) k` in another file is the same function each time | the limit as an argument of `list_end`, and `... @ total stateless` in the type of `word_is` |
| `levels`, `codes`, `pairs`, `mode` | nothing here needs them | |
| `areas` | adds pixels of a raster by code | only its script `voxc` is used |

## Speed

On an Apple M4 Pro, made-up tables: 114 watersheds, 338 villages with 443 rows, 876 overlaps, 84,891 works and 2,676 bodies take 0.03 s, and less than 0.5 s with reading and writing. The largest tables of the rule, with 1,000,000 lines in six of them and 100 years, take about 4 s, 6 s with reading and writing, and 1.6 GB. Both include the arrays of the lines to write.
