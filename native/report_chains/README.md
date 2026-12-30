# Whole chains of the reports: from the tables to the figures

The [rule](../../experiments/coverage/chains/rule_1.md), sections 2 to 4, in Vox: the use of the land on slopes and plains (299), the area with a pattern of drought and the share of the land in drought in each year (317), and the share of the land in watersheds that are good for fish (320, and the second place of 317). One question has all inputs of an entry and gives all its final figures. The steps are proved one by one in [native/watershed_texts](../watershed_texts/README.md) and [native/village_texts](../village_texts/README.md). Here every hand-over between them is inside one contract, with exact fractions. Each figure is rounded once, when it is given.

```
native/report_chains/build.sh                  # proves everything, links the runner and tests it, about 1 min
python3 -I native/report_chains/breaks.py      # deliberate mistakes, two at a time, or one kind: breaks.py LOOSE
```

Sections 5 to 8 of the rule are not here yet.

## Input and output

`native/build/report_chains/report_chains IN OUT`. Each line of IN is one question: whole numbers with blanks between them. OUT has one line for each.

| Entry | The words |
|---|---|
| 299 | `2 299 W 0 gaps absent single`, then for each of W watersheds 15 cells: its area; shrubs, barren land, trees, one crop in kharif, one crop outside kharif, two crops and three on the slopes; the same seven on the plains |
| 317 | `3 317 W Y gaps unknown weeks edge later often spell among`, then for each watershed the cell of its area and for each of Y years three cells: weeks of moderate drought, weeks of severe drought, length of the dry spells |
| 320 | `4 320 W Y gaps unknown crit c d dry`, then for each watershed the cell of its area and for each year three cells: water in rabi, in zaid, and in the whole year |

A cell is two words, a value and a reason: `7 0`, or `M` and why it is missing, 1 no layer, 2 no line, 3 differ, 4 blank, 5 no answer.

| Word | 0 | 1 |
|---|---|---|
| `gaps` | strict | skip |
| `absent` | missing | zero |
| `single` | both | kharif |
| `unknown` | open | fails |
| `edge`, `later` | at least | above |
| `among` | all | one |
| `dry` | out | zero |

An answer begins with 0. Behind it stand figures, each with its reason, and numbers that stand alone:

| Entry | |
|---|---|
| 299 | eight means: shrubs, barren land, trees and farmland on the slopes, then on the plains; for each the number of watersheds that it uses, alone; for each watershed its farmland on slopes and plains |
| 317 | matched area; matched share; for each year the share in drought; for each year its number of watersheds, alone; for each watershed: both, one, count, number of years with known weeks alone, sum of the known spells, number of years with a known spell |
| 320 | good share; good area; for each watershed score and flag; the number of watersheds used, alone; for each watershed the mean shares of rabi and zaid, and the trend |

Shares that are given are millionths, but those of 299 are in the unit of the input. A question that is refused has one number alone: 2 no question, 11 *Argument*, 12 *Size*, 13 *Range*, the first that holds. Example 3.8 of the rule:

```
3 317 1 1 1 1 5 0 1 2 2 1 1 0 0 0 0 0 0 0
0 0 0 0 0 M 5 0 0 0 0 0 0 0 1 0 0 1 0
```

`done`, the exit codes 0, 1 and 3, and all that concerns files are those of native/watershed_texts: `run.ml` is the same text but for the name.

## From where to where

*In full*: one question takes the numbers with which the catalogue begins and gives the figures of the entry, with one contract.

| No. | | Steps in between, no number of which leaves the proof |
|---|---|---|
| 299 | in full | missing lines read as 0; the farmland of each watershed on each side; eight means weighed with the areas |
| 317 | in full | weeks of each year; which years count; how many; the mean spell as a fraction; two tests, and whether both and whether one holds; the area of those with both; for each year the watersheds that are looked at, their tests and the mean weighed with the areas |
| 320 | in full | dry years; two means of ratios as fractions; the trend; three tests, score and flag; the good area and its share. The second place of 317 takes these figures |

Taken as given: the shares, weeks, spells, surfaces and areas, from the layers. Before them stand reading the sheets, and turning decimals into whole units.

## Proved

**The program** (`contract` in [build.sh](build.sh)). For each file it gives one line for each line, and each is right by the second statement for the line in its place. All proved code is total. Numbers are of any size.

**One answer only** (`no_other`, `no_other_values`). Two answers that are right for a line are equal.

**The second statement** gives every final figure from the places of the line itself. No list, cell or figure of a step stands in it:

| | Definition | Second statement |
|---|---|---|
| a missing line as 0 | the cell is changed before the first step | what a place adds, and why it is not known |
| farmland | the strict total of a list from which one crop was taken | four places added in the other order, one of them on a condition |
| means | lists of pairs, x beside y | what the watersheds at places p, p + 30, ... add |
| weeks and their test | a total is a cell, the test a cell of the next total | what is left above the limit is at least 0, or 1 |
| frequent, long | conditions on fractions of the step of patterns | n · limit ≤ sum, in whole numbers |
| mean of ratios | sums of fractions, with dry years changed to 0 / 1 | sums over one lower number for all years. A dry year adds nothing and is one of the years |
| score | 34, 33 and 33 for the tests that hold | what is left of 100 when 34, 33 or 33 go for those that do not |
| watersheds of a year | taken out of three lists that run beside each other | those that are known to have neither sign are left out |
| refusals | what is in its range | what is outside |

The trend, the ratios without dry years and the count of a row are taken from the second statement of native/watershed_texts, which says them in its own words by places of the line.

**What the words mean.** `words.ml` and `letters.ml` have an equation for each of 215 words of the format and the second statement, and `marks.py` holds each against the text of its definition. Those of the shared files are taken from the `build.sh` of native/watershed_texts and proved again here.

## What the contract does not say

- That the rule is right, or that both statements read it right.
- Anything on how the final figures lie: that a share is at most 1,000,000, that the order of the watersheds has no effect, that a year more changes nothing in the others. There are no laws of this kind here.
- That the figures are those of the steps when these are asked one by one: only that they are what the words of the rule say. The definition uses the same functions, so it is so.

## Reused, changed, proved again

Taken from native/watershed_texts without a changed line, 22 files with 1,362 lines: words, cells, rows, grids, marks, patterns, the reading and writing of lines, the second statements of rows, grids and marks, and their laws. No finished folder was changed.

The new text has 774 lines (654 without the lines that open files), by `experiments/reuse/count.py`: 314 definition and second statement, 452 laws, 8 code.

| Of the 654 lines | Definition | Second statement | Laws | |
|---|---|---|---|---|
| the calculation itself, new here | 17 | 20 | 73 | reading a missing line as 0, the choice of crops, tests of weeks, `one`, the watersheds of a year, dry years, the score |
| said or proved again, as the finished text did not fit | 0 | 12 | 21 | see below |
| only glue | 95 | 98 | 318 | 511 lines, 78%: a cell from a figure, columns of a grid, the order of the answer, arguments, ranges and refusals |

What made joining hard:

1. **Two folders use the same names.** native/village_texts and native/watershed_texts both have a `cell_spec`, a `plain` and a `place_laws`. One program can have one of each. So section 7 of village_texts, the score for fish, is said and proved again here, with a limit c / d and exact ratios instead of percents, and with a missing trend as a cell and not as a number set aside for it.
2. **A law can carry too much.** *Only one answer* for the five cases of a question is proved in `entry_laws` of watershed_texts, behind all 16 entries. Its ten lines are proved again rather than linked with all of these.
3. **A step reads places, and a hand-over has none.** The second statements of the finished steps say a figure by places in the line. When `absent` turns a missing line into 0, or the step before has made the number, there is no place to name. So 299 has sums of its own (`land_...`), and 317 and 320 use those over marks (`marked_plain`), which take what each watershed adds.
4. **A changed list needs a law.** `dry` = `zero` puts 0 / 1 in the place of a year. That the sum of the ratios stays the same and only the number of years grows is one law, `dry_is`.

What made it easy: figures of a step were exact fractions with a reason from the start, so nothing was rounded between the steps, and `judged`, `both` and `put_marked`, made for 311 and 316, fit without a change.

## Tested only

- `examples.py`: the examples of sections 2 to 4 and 9 of the rule; 652 questions more with their answers written out, which `model.py` has no part in; each cell missing alone and each two together, in 3,126 questions; refusals, with each argument that is wrong in five ways beside each kind of wrong cell and each wrong size; and questions by chance against `model.py`. 30,180 in all.
- `model.py`: the rule once more in Python with fractions, by the same author. It finds slips and no wrong reading.
- `effects.py` changes each of 820 words of 11 questions alone. Each leads to another answer, but for those that are listed there with the reason.
- `runner_test.py`: 63 runs, among them 100,000 watersheds, 100 years, and one more of each.
- `against_reference.py` compares the program with [a second one](../../reference/report_chains/README.md), which another author wrote from the words of the rule alone. For the seeds 1, 4 and 5 and 2,000 questions of each entry, 18,000 in all, 0 answers differ, 6,660 of them refusals by name. `build.sh` runs a few when it is there.
- `breaks.py` plants 213 mistakes. 8 more changes are no mistake and are accepted.

| Kind | | Rejected by |
|---|---|---|
| in the definition | 122 | a proof, and an answer written out |
| in what native/watershed_texts hands from step to step | 13 | a proof, and an answer written out |
| in the second statement, which then says less | 16 | a law |
| in both statements and the laws alike | 22 | `words.ml`, which repeats the text, and an answer written out |
| in `model.py` | 11 | `examples.py` |
| steps on trust, false laws, laws that are not total or say less, hidden words, a changed file of another folder, emptied tests, another compiler, solver or interpreter | 29 | `build.sh` |

For each mistake in the definition, also those that a proof rejects, the program was built without the laws, as if the mistake were in all statements alike. An answer that is written out in `examples.py` finds each. The mistakes inside of the shared steps, in the words and in `run.ml` are planted in native/watershed_texts.

`crit` has no question with up to 100 years that tells 10^9 from 10^9 - 1, or 0 from 1. We looked for one, but did not prove that there is none. The tests have the limits 294,000,000 and 486,000,000 with the numbers one below.

## Trusted

Vox with its extensions and Z3, by checksum; the array library of Vox; the step `code_of` of native/zones, which takes a character as its number; and [run.ml](run.ml), which is that of native/watershed_texts.

## How the words were read

- **The mean spell** is given as sum and number, not in lowest terms: 6 and 3 for a mean of 2.
- **k** is given also when its figure is `M`. A watershed with the area 0 counts, and one that is not looked at in a year does not.
- **The order of the cells** is watershed by watershed, the number before the area.
- **Range** is asked before a missing line is read as 0, and for cells that play no part, such as the crop outside kharif.
- **The farmland** of a watershed can be more than 1,000,000. It is not refused.
- **`dry` = `zero`** takes a year whose whole is 0 as a share of 0 also when its rabi is above 0.
- **A count that does not fit the words** makes the line no question (2). In 299 a watershed has 15 cells whatever Y is, so another Y than 0 is *Size* when these are there.
