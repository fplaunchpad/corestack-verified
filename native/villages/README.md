# Water bodies, villages and census

Tables joined by key: the villages of each watershed, the people of a village and of a watershed, the employment works by region, year and category, and the census record of each water body. The rule in words is [rule.md](../../experiments/pipelines/C/rule.md). All of it is here, with every argument and every refusal, except appendix A, which the caller does.

```
villages/build.sh              # checks everything in 5 s, links the runner, runs the worked examples; needs Vox and z3
python3 villages/breaks.py     # 48 deliberate mistakes, and what rejects each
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
| `whole.ml` | `run`, the code from the tables to the outcome |
| `totals.ml`, `people_laws.ml`, `works_laws.ml` | Laws of steps 5 and 7 |
| `run.ml` | Reads and writes numbers. Not proved |
| `edges.ml` | The 18 examples of the rule and the order of the refusals, run as tests |

## What is proved

**One contract**, `Whole.run`: for any tables, with any numbers in them, the outcome `o` has `is_outcome t o`. It is either `Refused s`, where `s` is the number of the first failing check, or `Accepted r`, where no check fails and each number in `r` is the one that the definition gives. A refusal has no place for a result. There is a line in `r` for each watershed, village, overlap, body and point.

The definitions state each figure from the input tables, without the arrays of the code. They are sums or best lines over a whole table. A region of a work, the home of a village and the lowest village of a work are defined by their number, as in the rule.

**Laws**, for accepted tables:

| Law | Says |
|---|---|
| `People_laws.people_kept` | with `carry` 0 or 2, for each village whose people are known: the rest is at least 0, and the rest and what each watershed got from the village add up to 100 times its people |
| `People_laws.nobody_lost` | the same for the results: people of all watersheds and all rests are 100 times the people of all villages, with -1 counted as 0 |
| `People_laws.none_left` | with `carry` 2 a village that takes part and has a home has no rest |
| `Works_laws.works_kept` | with `have` 1: the five numbers add up to all works, for watersheds and for villages; the totals of all regions add up to `counted`, for watersheds, and for villages with `shared` 0 |

`bounds.ml` has the ranges: people of a watershed are at most 10^13 in hundredths, an area from the capacity is the exact quotient, and the difference that stands for no area is larger than every other (`Bounds.difference_at`). The products of steps 4 and 10 are taken in numbers without a bound.

## What is not proved

- That the definition is what the rule means. The examples in `edges.ml` are tests of this.
- That any order of the village rows or of the works gives the same results.
- That with `shared` 1 the entries of the table are at least `counted`.
- That shares lie between 0 and 10,000, and that the definition allows only one outcome.
- That the program ends when there is not enough memory. Each loop is proved to end, but `Fill.blank`, which makes an array, is not a total function.
- `run.ml`: reading, the order of the numbers, and the names.
- The Vox compiler, Z3 and the primitives of its array library are trusted.

## Input

Whole numbers with white space between them. First 12 arguments: slack, parts, carry, first, last, unknown, shared, have, least, unit, noarea, keep. Then 11 tables, each its length and then its lines: watersheds (area); villages (area); village rows (village, people, literate, SC, ST); overlaps (watershed, village, area); works (watershed, year, category); works in villages (work, village); water bodies (area); bodies in watersheds (body, watershed); bodies in villages (body, village); census points (spread area, capacity, depth); points near bodies (point, body).

Input that is not of this form stops the program with exit code 2 and no output.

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
| `levels`, `codes`, `pairs`, `mode`, `spelled` | nothing here needs them | |
| `areas` | adds pixels of a raster by code | only its script `voxc` is used |

## Speed

On an Apple M4 Pro, made-up tables: 114 watersheds, 338 villages with 443 rows, 876 overlaps, 84,891 works and 2,676 bodies take 0.02 s, and 0.05 s with reading and writing. The largest tables of the rule, with 1,000,000 lines in six of them and 100 years, take 2.5 s, 4.2 s with reading and writing, and 1.4 GB.
