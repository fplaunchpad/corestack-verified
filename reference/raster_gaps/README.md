# A plain program for the gaps of a raster

It follows the words of `experiments/coverage/images/rule_8.md`, sections 0, 1 and 2, and nothing else. It is a test for other programs: it is not verification and proves nothing. Only the standard library of Python is used. Run in this folder with `../../.tools/venv/bin/python`.

- `raster_gaps.py`: the rule. `answer(question)` takes any question.
- `examples.py`: the worked examples 1 to 11, and signs of sums of roots worked out by hand. 16 checks, all agree.
- `made_up.py [SEED [COUNT]]`: made-up questions, and how often they reach each case. It ends with an error when a case is too seldom, or when an answer is not the one it works out itself. 2,000 questions take 3 seconds.
- `made_up.py SEED COUNT --write`: the same questions with their answers as text, in the form below. 2,000 are 4 MB.

**For a comparison.** `made_up.made(seed, count)` gives `(question, cases, answer)`, all from `made_up.py` alone. `made_up.questions(seed, count, answer)` gives `(question, answer(question), cases)` for any function `answer`, and compares nothing. `made_up.large(seed)` gives `(name, question, answer)` for six larger rasters, up to 4,000 columns or rows.

## The form of a question and of an answer

One line of JSON for each question: a list of two objects, the question and its answer. Every number is a whole number without a point or an exponent. Missing (`M`) is `null`. Words are in double quotes and are those of the rule. The members of an object are found by their names. Their order says nothing. The order of a list does.

```
[{"question": "gaps", "cells": [[0, null, 9], [4, -1, null]], "low": 0, "reach": "size", "tie": "mean", "a": 10, "b": 1}, {"values": [[0, 44, 90], [40, 61, 90]], "marks": [[0, 1, 0], [0, 1, 1]]}]
[{"question": "gaps", "cells": [[5, null, null]], "low": 0, "reach": 1, "tie": "row", "a": 1, "b": 1}, {"values": [[5, 5, null]], "marks": [[0, 1, 2]]}]
[{"question": "gaps", "cells": [[5]], "low": 0, "reach": 0, "tie": "mean", "a": 1, "b": 1}, {"refused": "Reach"}]
```

- `cells`: a list of rows from the top down, each a list of its cells from left to right. So H is the number of rows and W the length of each.
- `low`, `a`, `b`: numbers. `reach`: a number, or `"size"`. `tie`: `mean`, `column` or `row`.
- The answer: `values`, the raster of the answers in the form of `cells`, each a number or `null`, and `marks`, a raster of 0, 1 and 2.
- A question that is refused has the answer `{"refused": NAME}` and nothing else. NAME is `Size`, `Reach`, `Low`, `Value` or `Scale`.

Rows of different length, or a word that is no choice, stop the program with `ValueError`. The made-up questions have none.

## Two ways

| | `raster_gaps.py` | `made_up.py` |
|---|---|---|
| the nearest cell of a quarter | all valid cells of the raster are looked at | column by column from the gap outwards, until no nearer cell can come |
| a tie | the smallest abs(x - i), or abs(y - j) | the first, or the last, that was found |
| the rounding | halving, with the sign of a sum of roots found by whole numbers alone | decimal numbers of 45 digits. Nearer than 10^-15 to a half, the parts of the n without a square say whether it is one. If not, 450 digits decide |

Both programs have one author, so a wrong reading of the words would be in both.

## The words

No figure of the examples is wrong, and no sentence was found with two readings that give two answers. Read as written: a cell below `low` can still be out of its range, and is refused then. For `size` nothing can be refused as `Reach`. A list without a row, and rows without a cell, are both `Size`.

## What the made-up questions reach

In 2,000 questions with seed 1, of which 546 are refused. Each case occurs at least 20 times for the seeds 1 to 10, and both programs agree on all of these questions. Refused: each fault below 21 times or more, and each two names at once, 21 times.

| Case | Questions |
|---|---|
| a is 1 | 799 |
| a is 1,000,000,000 | 204 |
| b is 1 | 853 |
| b is 1,000,000,000 | 191 |
| low is -1,000,000,000,000,000 | 502 |
| low is 1,000,000,000,000,000 | 39 |
| reach is 1 | 83 |
| reach is 10,000 | 278 |
| `tie` is `mean` | 467 |
| `tie` is `column` | 517 |
| `tie` is `row` | 470 |
| `reach` is `size` | 511 |
| `reach` is a number | 943 |
| one row | 220 |
| one column | 237 |
| one cell | 84 |
| no gap | 105 |
| no valid cell | 39 |
| more columns than rows | 556 |
| more rows than columns | 379 |
| a cell is -1,000,000,000,000,000 | 69 |
| a cell is 1,000,000,000,000,000 | 41 |
| a cell is at `low` | 351 |
| a cell is one below `low` | 157 |
| a valid cell below 0 | 888 |
| a valid cell is 0 | 188 |
| a valid cell on a half, above 0 | 101 |
| a valid cell on a half, below 0 | 111 |
| a gap with 0 quarters | 190 |
| a gap with 1 quarters | 1114 |
| a gap with 2 quarters | 922 |
| a gap with 3 quarters | 358 |
| a gap with 4 quarters | 140 |
| a gap with a number below `low` | 58 |
| a gap with a number below `low`, filled | 179 |
| a filled gap in the first row | 1199 |
| a filled gap in the first column | 1225 |
| a filled gap in the last row | 1211 |
| a filled gap in the last column | 1219 |
| a filled gap in the last column, with a cell of its own column | 790 |
| upper left is empty, as it has no valid cell | 976 |
| upper left is empty by `reach` | 135 |
| lower left is empty, as it has no valid cell | 1261 |
| lower left is empty by `reach` | 122 |
| upper right is empty, as it has no valid cell | 1269 |
| upper right is empty by `reach` | 123 |
| lower right is empty, as it has no valid cell | 1347 |
| lower right is empty by `reach` | 129 |
| n is at the reach, `size` | 47 |
| n is at the reach, a number | 256 |
| n is at the reach, and neither in the own row nor column | 89 |
| n is one or two beyond the square of the reach | 186 |
| a quarter is lost by the reach and another is not, `size` | 59 |
| a quarter is lost by the reach and another is not, a number | 111 |
| a tie of 2, upper left | 301 |
| a tie of 2, lower left | 142 |
| a tie of 2, upper right | 141 |
| a tie of 2, lower right | 121 |
| a tie of 3, upper left | 25 |
| a tie of 3, lower left | 29 |
| a tie of 3, upper right | 31 |
| a tie of 3, lower right | 31 |
| a tie of 4, upper left | 30 |
| a tie of 4, lower left | 26 |
| a tie of 4, upper right | 31 |
| a tie of 4, lower right | 31 |
| a tie of 2, `mean` | 163 |
| a tie of 2, `column` | 157 |
| a tie of 2, `row` | 164 |
| a tie of 3, `mean` | 42 |
| a tie of 3, `column` | 39 |
| a tie of 3, `row` | 35 |
| a tie of 4, `mean` | 42 |
| a tie of 4, `column` | 38 |
| a tie of 4, `row` | 38 |
| a tie of 2, where `mean` gives another answer than both others | 132 |
| a tie of 2, where `column` gives another answer than both others | 134 |
| a tie of 2, where `row` gives another answer than both others | 138 |
| a tie of 3, where `mean` gives another answer than both others | 38 |
| a tie of 3, where `column` gives another answer than both others | 34 |
| a tie of 3, where `row` gives another answer than both others | 31 |
| a tie of 4, where `mean` gives another answer than both others | 35 |
| a tie of 4, where `column` gives another answer than both others | 31 |
| a tie of 4, where `row` gives another answer than both others | 32 |
| the nearest cell is in the own column, above | 1020 |
| the nearest cell is in the own column, below | 1045 |
| the nearest cell is in the own row, at the left | 1033 |
| the nearest cell is in the own row, at the right | 1064 |
| the answer is below 0 | 758 |
| the answer is 0 | 295 |
| the answer is above 0 | 857 |
| all quarters have one distance | 627 |
| the distances of the quarters differ | 871 |
| an exact half above 0 | 234 |
| an exact half below 0 | 200 |
| an exact half, and each quarter has it | 154 |
| an exact half of several values, and the distances have a ratio without a root | 113 |
| an exact half of several values at one distance | 233 |
| an exact half of several values, and the distances have a ratio with a root | 47 |
| nearer than 10^-4 to a half, above it | 127 |
| nearer than 10^-4 to a half, below it | 127 |
| nearer than 10^-12 to a half, above it | 43 |
| nearer than 10^-12 to a half, below it | 43 |

Faults: Scale: b 0; Scale: b 1,000,000,001; Value: a cell -1,000,000,000,000,001, below `low`; Size: rows without a cell; Reach: reach -1; Size: 4,001 rows; Reach: reach 0; Value: a cell -1,000,000,000,000,001; Size: 4,001 columns; Scale: a 0; Low: low -1,000,000,000,000,001; Value: a cell 1,000,000,000,000,001; Scale: a 1,000,000,001; Low: low 1,000,000,000,000,001; Reach: reach 10,001; Size: no row.

**Planted faults.** 40 wrong copies of `raster_gaps.py` were asked the 2,000 questions of seed 1. All were found, the fewest by 21 questions (*Low* asked before *Reach*), 36 (a row without a cell let through) and 47 (4,001 rows let through).

**Not tested.** `ValueError`. Rasters near 4,000 by 4,000, for which this program is too slow. Large rasters are only those of `large`.
