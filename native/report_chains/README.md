# Whole chains of the reports: from the tables to the figures

The [rule](../../experiments/coverage/chains/rule_1.md), sections 2 to 4, in Vox: the use of the slopes and plains of a tehsil (299), the area with a pattern of drought and the share of the cropped land in drought in each year (317), and the share of the cropped land in watersheds that are good for fish (320, and the second place of 317). One question has all inputs of an entry and gives all its final figures. The steps are proved one by one in [native/watershed_texts](../watershed_texts/README.md) and [native/village_texts](../village_texts/README.md). Here every hand-over between them is inside one contract, with exact fractions. Each figure is rounded once, when it is given.

```
native/report_chains/build.sh                  # proves everything, links the runner and tests it, about 1 min
python3 -I native/report_chains/breaks.py      # deliberate mistakes, two at a time, or one kind: breaks.py LOOSE
```

Sections 5 to 8 of the rule are in [native/village_chains](../village_chains/README.md).

## Input and output

`native/build/report_chains/report_chains IN OUT`. Each line of IN is one question: whole numbers with blanks between them. OUT has one line for each.

| Entry | The words |
|---|---|
| 299 | `2 299 W 0 gaps absent single over`, then for each of W watersheds 17 cells: its area; its share of plains and its share of slopes, both of the whole watershed; shrubs, barren land, trees, one crop in kharif, one crop outside kharif, two crops and three on the slopes; the same seven on the plains |
| 317 | `3 317 W Y gaps unknown weeks edge later often spell among`, then for each watershed the cell of its cropped area and for each of Y years three cells: weeks of moderate drought, weeks of severe drought, length of the dry spells |
| 320 | `4 320 W Y gaps unknown crit c d dry`, then for each watershed the cell of its cropped area and for each year three cells: water in rabi, in zaid, and in the whole year |

A cell is two words, a value and a reason: `7 0`, or `M` and why it is missing, 1 no layer, 2 no line, 3 differ, 4 blank, 5 no answer.

| Word | 0 | 1 |
|---|---|---|
| `gaps` | strict | skip |
| `absent` | missing | zero |
| `single` | both | kharif |
| `over` | parts | whole |
| `unknown` | open | fails |
| `edge`, `later` | at least | above |
| `among` | all | one |
| `dry` | out | zero |

**Which area.** The program weighs with the area that it is given, and no proof can say that it is the right one. In 299 it is that of the whole watershed. The 14 shares are parts of the plains and slopes together, so with `over` = `parts` a watershed weighs its area times the sum of its shares of plains and of slopes. With `whole` it weighs its area, as in the code of CoRE Stack, which so gets too much. When the area or one of the two shares is missing with `parts`, the weight is, and its reason is the first in the order area, plains, slopes. In 317 and 320 the area is that of the land cropped in any year, and every share is a share of that land. In 299 a watershed without a line for slopes can have slopes all the same. With `absent` = `missing` and `skip` it is left out, and the number of watersheds that are used stands beside the mean; with `missing` and `strict` the mean is `M`. `zero` counts it as if it had no such slopes.

**What the caller of 299 does.** It joins the sheets by UID and converts units. The area, the plains and the slopes are `area_in_ha`, `plain_area_percent` and `slopy_area_percent` of the sheet `terrain`. The line takes an area in **cm²**, 100,000,000 for a hectare, and at most 10^14, and each share in **ten-thousandths of a percent**, 10,000 for a percent, and at most 1,000,000. A watershed that has no line in the sheet `terrain` has all three missing with the reason 2: with `skip` it is left out, and with `strict` each mean is `M`.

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
| 299 | in full | missing lines read as 0; the farmland of each watershed on each side; the weight of each watershed, as a whole number; eight means with these weights |
| 317 | in full | weeks of each year; which years count; how many; the mean spell as a fraction; two tests, and whether both and whether one holds; the area of those with both; for each year the watersheds that are looked at, their tests and the mean weighed with the areas |
| 320 | in full | dry years; two means of ratios as fractions; the trend; three tests, score and flag; the good area and its share. The second place of 317 takes these figures |

Taken as given: the shares, weeks, spells, surfaces and areas, from the layers. Before them stand reading the sheets, and turning decimals into whole units.

## Proved

**The program** (`contract` in [build.sh](build.sh)). For each file it gives one line for each line, and each is right by the second statement for the line in its place. All proved code is total. Numbers are of any size. What ties the program that runs to this is the type of `Program.next`, which [run.ml](run.ml) asks for one line after the other and which `said.txt` has in full: the lines from a place on are the one that it gives and then those from the later place on, which is further on in the input, and it ends only where no line is left. `Program.first` is the start of the input. The loop in `run.ml` that asks it and writes each line is read and tested, and not proved.

**One answer only** (`no_other`, `no_other_values`). Two answers that are right for a line are equal.

**The second statement** gives every final figure from the places of the line itself. In 299 no list, cell or figure of a step stands in it. In 317 and 320 the reasons, sums and tests of a watershed have names, and are used in more than one figure; each is said by places:

| | Definition | Second statement |
|---|---|---|
| a missing line as 0 | the cell is changed before the first step | what a place adds, and why it is not known |
| farmland | the strict total of a list from which one crop was taken | four places added in the other order, one of them on a condition |
| means | lists of pairs, x beside y | what the watersheds at places p, p + 34, ... add |
| weight | a cell, made of three cells | a product of numbers at three places, and the first reason of the three |
| weeks and their test | a total is a cell, the test a cell of the next total | what is left above the limit is at least 0, or 1 |
| frequent, long | conditions on fractions of the step of patterns | n · limit ≤ sum, in whole numbers |
| mean of ratios | sums of fractions, with dry years changed to 0 / 1 | sums over one lower number for all years. A dry year adds nothing and is one of the years |
| score | 34, 33 and 33 for the tests that hold | what is left of 100 when 34, 33 or 33 go for those that do not |
| watersheds of a year | taken out of three lists that run beside each other | those that are known to have neither sign are left out |
| refusals | what is in its range | what is outside |

The trend, the ratios without dry years and the count of a row are taken from the second statement of native/watershed_texts, which says them in its own words by places of the line.

**How the figures lie** (the last part of `contract`; [figure_laws.ml](figure_laws.ml)). For every line and every right answer to it:

- 317 and 320: each share is missing, or is from 0 to 1,000,000, and the matched area and the good area are at most the sum of the known areas.
- 317: a watershed for which both signs are given as 1 has 1 for one sign too.
- 320: the flag is 1 exactly when the score is 100, and the two are missing together.
- 299: when all shares that a mean uses lie between two whole numbers, so does the mean, as it is given. So it lies between the smallest and the largest of them.
- 299: a weight is never rounded. A mean that is given is the whole number nearest to the quotient of two sums over the watersheds that count, of weight · share and of weight. The weight is area · (plains + slopes) with `parts` and the area with `whole`. The law says so in whole numbers, without a fraction.
- 299: a watershed counts when its area is known, with `parts` its plains and slopes too, and the share, or for the farmland each crop that is asked for, is known or is read as 0. The number beside a mean is how many count. The mean is there exactly when all count, or with `skip` at least one, and their weights add up to more than 0.

The last two have their own words in [figure_plain.ml](figure_plain.ml), made of the places of the line, and none of the second statement of section 2. So a limit that the rule does not have, such as another weight from 61 watersheds on, is refused also when it stands in both statements alike.

**What the words mean.** `words.ml` and `letters.ml` have an equation for each of 229 words of the format and the second statement, and `marks.py` holds each against the text of its definition. Those of the shared files are taken from the `build.sh` of native/watershed_texts and proved again here.

**What the statements are read as.** [said.txt](said.txt) is what the compiler reads in all statements of `contract.ml`, with every name in full. It has the 8 types that they reach, all types and laws of `program.ml`, the names of the 198 words, and checksums of the statements of `contract.ml` and `premises.ml`, of the equations and of the definitions of all words. [said.py](../said.py) makes it anew in each build and compares it with the text that is kept here. So when a statement, a type or a word gets another meaning, the build stops, however the change is written. One word with a star is an exception, the answer to a question: its definition is neither in it nor in its checksums. `right_values` and `no_other_values` say what it is. One word has no equation and stands there with its definition: `code_of`, which is a step on trust. After a wanted change the new text is `native/build/report_chains/said.txt`, and `said_whole.txt` beside it has in full what the checksums stand for.

## What the contract does not say

- That the rule is right, or that both statements read it right.
- That the areas and shares are the right ones. In 317 and 320 a larger area than that of the cropped land gives other figures, and all proofs hold. In 299 plains and slopes together can be above 1,000,000, and that is not refused.
- That a mean of 299 is at most 1,000,000. It is for shrubs, barren land and trees, by the law above. The farmland adds up to four shares, whose sum can be more, and that is not refused.
- That a mean share of rabi or zaid is at most 1,000,000: it can be more when a season has more water than its year, and this is not refused.
- That the order of the watersheds has no effect on the means, areas and shares. We expect it, as each is a sum over the watersheds, and have not proved it. With `strict` the reason that is given does go by the order.
- That a year of 317 stands alone. It does not: with `among` = one, more weeks in one year can give a watershed its first sign, so that it is looked at in the other years too, and their shares can fall.
- That the figures are those of the steps when these are asked one by one: only that they are what the words of the rule say. The definition uses the same functions, so it is so.

## Reused, changed, proved again

Taken from native/watershed_texts without a changed line, 22 files with 1,362 lines: words, cells, rows, grids, marks, patterns, the reading and writing of lines, the second statements of rows, grids and marks, and their laws. No finished folder was changed.

The new text without the laws for a reader has 681 lines, and 120 more open files. [glue.txt](glue.txt) has the kind of each function, and [glue.py](glue.py) adds them up. Which kind a function has is our judgement, made by hand; the sums are not. The glue has two parts: the *frame*, which reads the question, refuses and writes the answer, as each program does, and what *joins* two steps. `build.sh` runs it, and it fails when a function has no kind.

| Lines | Definition | Second statement | Laws | Code | Together | |
|---|---|---|---|---|---|---|
| the calculation itself, new here | 19 | 22 | 78 | 0 | 119, 17% | reading a missing line as 0, the choice of crops, the weight of a watershed, tests of weeks, `one`, the watersheds of a year, dry years, the score |
| said or proved again, as the finished text did not fit | 0 | 15 | 21 | 0 | 36, 5% | see below |
| glue, the frame | 61 | 55 | 194 | 1 | 311, 46% | arguments, ranges and refusals, the order of the answer, a cell from a figure |
| glue that joins two steps | 35 | 40 | 140 | 0 | 215, 32% | columns of a grid, the figures of a watershed for the next step, sums over the watersheds |
| how the figures lie, for a reader | 0 | 24 | 137 | 0 | 161, not in the 681 | |

What made joining hard:

1. **Two folders use the same names.** native/village_texts and native/watershed_texts both have a `cell_spec`, a `plain` and a `place_laws`. One program can have one of each. So section 7 of village_texts, the score for fish, is said and proved again here, with a limit c / d and exact ratios instead of percents, and with a missing trend as a cell and not as a number set aside for it.
2. **A law can carry too much.** *Only one answer* for the five cases of a question is proved in `entry_laws` of watershed_texts, behind all 16 entries. Its ten lines are proved again rather than linked with all of these.
3. **A step reads places, and a hand-over has none.** The second statements of the finished steps say a figure by places in the line. When `absent` turns a missing line into 0, or the step before has made the number, there is no place to name. So 299 has sums of its own (`land_...`), and 317 and 320 use those over marks (`marked_plain`), which take what each watershed adds.
4. **A changed list needs a law.** `dry` = `zero` puts 0 / 1 in the place of a year. That the sum of the ratios stays the same and only the number of years grows is one law, `dry_is`.

What made it easy: figures of a step were exact fractions with a reason from the start, so nothing was rounded between the steps, and `judged`, `both` and `put_marked`, made for 311 and 316, fit without a change.

## Tested only

- `examples.py`: the examples of sections 2 to 4 and 9 of the rule, 2.9 to 2.12 for the weights among them; 1,938 questions more with their answers written out, which `model.py` has no part in, 1,245 of them on the weights of 299: from one millionth of a unit to 2 · 10^20, 0 from each of the three numbers, and each of the three missing alone and each two with each reason, a watershed without a line for all three, and 300 watersheds of which the last weighs more; ten that the second review made; each cell missing alone and each two together, strict with all other values different in 3,126 questions, and strict and with skip in 51,600, where limits of 0, an area of 0 and one cell missing in twelve years come in; refusals, with each argument that is wrong in five ways beside each kind of wrong cell and each wrong size; and questions by chance against `model.py`. 83,197 in all.
- `model.py`: the rule once more in Python with fractions, by the same author. It finds slips and no wrong reading.
- `effects.py` changes each of 932 words of 12 questions alone. Each leads to another answer, but for those that are listed there with the reason.
- `runner_test.py`: 63 runs, among them 100,000 watersheds, 100 years, and one more of each.
- `against_reference.py` compares the program with [a second one](../../reference/report_chains/README.md), which another author wrote from the words of the rule alone. For the seeds 1, 4 and 5 and 2,000 questions of each entry, 18,000 in all, 0 answers differ, 7,080 of them refusals by name. `build.sh` runs 200 of each entry when it is there.
- `breaks.py` plants 275 mistakes. 8 more changes are no mistake and are accepted.

| Kind | | Rejected by |
|---|---|---|
| in the definition | 133 | a proof, and an answer written out |
| in what native/watershed_texts hands from step to step | 13 | a proof, and an answer written out |
| in the second statement, which then says less | 16 | a law |
| in both statements and the laws alike, 11 of them made by the first review, 6 by the second and 3 by the third | 45 | `words.ml`, which repeats the text, and an answer written out; for the three of the third review also a law for a reader |
| in `model.py` | 13 | `examples.py` |
| in the statements, or in a type or a word of them, so that they say less or could | 19 | `marks.py` or `said.py`. All proofs hold |
| steps on trust, false laws, laws that are not total or say less, hidden words, a changed file of another folder, emptied tests, a function without its kind, another compiler, solver or interpreter | 36 | `build.sh` |

The first review also exchanged the two tests of the weeks. That mistake was here before.

For each mistake in the definition, also those that a proof rejects, the program was built without the laws, as if the mistake were in all statements alike. An answer that is written out in `examples.py` finds each. The mistakes inside of the shared steps, in the words and in `run.ml` are planted in native/watershed_texts.

No question with up to 100 years tells `crit` = 10^9 from 10^9 - 1, or 0 from 1, so no example can. This is worked out by hand and by a search, not in Vox. Let S be the rises less the falls and V the spread of the years, at most 100 · 99 · 205 = 2,029,500. The trend is taken as chance when 18 (|S| - 1)² · 10^8 ≤ `crit` · V.

- 0 and 1: with 0 this holds only for |S| = 1, and with 1 for another S only if V is at least 1.8 · 10^9.
- 10^9 and 10^9 - 1: the two differ only where 18 (|S| - 1)² = 10 V, as both sides are whole and V is below 10^8. Then |S| - 1 is 5 j and V = 45 j² for a whole j. No way to group up to 100 years by equal values gives such a V beside an S that is large enough. This is the proof of the second review; `crit.py` in [its folder](../../experiments/coverage/reviews/report_chains_2/crit.py) makes the search, and we made it once more, up to 100.

The tests have the limits 294,000,000 and 486,000,000 with the numbers one below.

## Trusted

Vox with its extensions and Z3, by checksum; the array library of Vox; the step `code_of` of native/zones, which takes a character as its number; and [run.ml](run.ml), which is that of native/watershed_texts.

## How the words were read

- **The mean spell** is given as sum and number, not in lowest terms: 6 and 3 for a mean of 2.
- **k** is given also when its figure is `M`. A watershed with the area 0 counts, and one that is not looked at in a year does not.
- **The order of the cells** is watershed by watershed, the number before the area.
- **Range** is asked before a missing line is read as 0, and for cells that play no part, such as the crop outside kharif.
- **The farmland** of a watershed can be more than 1,000,000. It is not refused.
- **`dry` = `zero`** takes a year whose whole is 0 as a share of 0 also when its rabi is above 0.
- **A count that does not fit the words** makes the line no question (2). In 299 a watershed has 17 cells whatever Y is, so another Y than 0 is *Size* when these are there.
