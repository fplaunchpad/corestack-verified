# A plain program for the patterns of a tehsil

It follows the words of `experiments/coverage/chains/rule_3.md`, section 5 with sections 1 and 8, and of the sections it names in other rules (entry 315), and nothing else. It is a test for other programs: it is not verification and proves nothing. Only the standard library of Python is used.
Run in this folder with `../../.tools/venv/bin/python`.

- `pattern_engine.py`: the rule. `answer(question)` takes any question.
- `examples.py`: the worked examples 5.1 to 5.12, those of section 8 that belong to section 5, and those of T1 sections 12, 15 and 16. 25 checks, all agree.
- `made_up.py [SEED [COUNT [KIND]]]`: made-up questions, 2,000 of each kind, about a minute in all. The kinds are `patterns`, `published` (the published table), `refused`, `two faults`, and `large` with 11 questions. It ends with an error when a case is too seldom, or when an answer is not the one it works out itself. `--cases` prints how many questions each case has.
- `made_up.py SEED COUNT KIND --write`: the questions with their answers as text, in the form below.
- `planted.py [SEED]`: faults planted in `pattern_engine.py`.

**For a comparison.** `made_up.made(seed, count, kind)` gives `(question, cases, answer)`, all from `made_up.py` alone. `made_up.questions(seed, count, answer, kind)` gives `(question, answer(question), cases)` for any function `answer`, and compares nothing.

## The form of a question and of an answer

One line of JSON for each question: a list of the question and its answer. Every number is a whole number without a point or an exponent. `M` is `null`. The members of an object are found by their names. A **cell** is `[number, reason]`, as `[5, 0]` or `[null, 4]`.

- `question`: `patterns`. `W`, `unknown` (`open` or `fails`), `unrated` (`stressed` or `blank`), `crit`.
- `columns`: each `{"years", "rows"}`, a row of cells for each watershed. `years` is the number of cells in a row, also when `W` is 0.
- `names`: each a list with `[text, reason]` for each watershed. A text is a string, or a list with the numbers of its signs. A sign that does not exist can only be written in the second way.
- `lists`: `null` when the layer is absent, or lines `[watershed, list of villages]`. The list, and each number in it, can be `null`.
- `values`: each `null`, or lines `[village, amount]`, the amount a number or `null`.
- `figures`: each `{"kind", "columns", "gaps"}`, for `years` also `limit`, for `name` also `table` (`aquifer` or `groundwater`). `columns` are places in `columns`, for `name` in `names` and for `village` in `values`, counted from 1.
- `patterns`: each `[counted, conditions]`, a condition `[figure, sign, [above, below]]`, the figure counted from 1, the sign one of `=`, `≠`, `>`, `<`, `≥`, `≤`.

Answer: `{"answer": {"watersheds", "patterns"}}`. A watershed is `[states, conditions that hold, intensity, unknown]`, with a cell and a number for each pattern. A pattern is `[watersheds it holds in, watersheds it is unknown in, 1 or 0]`, the last 1 when it is a pattern of the tehsil. A question that is refused has the answer `{"refused": NAME}`, with NAME `Argument`, `Size` or `Range`, and nothing else.

```
[{"question": "patterns", "W": 1, "unknown": "open", "unrated": "blank", "crit": 384145882, "columns": [{"years": 2, "rows": [[[1, 0], [null, 4]]]}], "names": [[["Safe", 0]]], "lists": null, "values": [], "figures": [{"kind": "mean", "columns": [1], "gaps": "skip"}, {"kind": "name", "columns": [1], "gaps": "skip", "table": "groundwater"}], "patterns": [[1, [[1, "=", [2, 2]], [2, "≠", [0, 1]]]]]}, {"answer": {"watersheds": [[[[0, 0]], [1], 0, 0]], "patterns": [[0, 0, 0]]}}]
```

A question whose `W` is out of range may lack everything else, or have anything in its place.

## The words

Twelve places that were open or could be read in two ways are settled in the rule. None is left that we know of.

An exact figure can need more digits than a limit can have: the mean of 30 shares with whole numbers near 10^14 has a denominator of up to 420 digits. Nothing is refused then, and the comparison is exact.

## Two ways

| | `pattern_engine.py` | `made_up.py` |
|---|---|---|
| a figure | a fraction | two whole numbers |
| a cell of a layer | line by line | all lines with the key together |
| a trend | each pair of years; one inequality | places in a sorted list; a whole-number root |
| the mean of shares | fractions in lowest terms | one common denominator |
| a name | sign by sign, by its number | patterns of text |
| a condition | the six comparisons of fractions | the sign of a · d - b · c |
| a list of villages | each village | the largest or the smallest known value, but for = and ≠ |
| the tehsil | counted along the way | from the finished table |

Both programs have one author, so a wrong reading of the words would be in both.

## What the made-up questions reach

A *slip* is a fault that changes the answer of a question. `made_up.py` works out each answer by the rule and once with each slip, so a question counts only when the slip shows. A *place* is something that a question has. `patterns` has 101 slips and 193 places, and each is reached by at least 20 of 2,000 questions for the seeds 1 to 10. With seed 1:

| | `mean` | `trend` | `part` | `total` | `years` | `there` | `name` | `village` |
|---|---|---|---|---|---|---|---|---|
| conditions with = | 295 | 295 | 272 | 291 | 312 | 288 | 315 | 325 |
| with ≠ | 356 | 361 | 328 | 305 | 348 | 334 | 327 | 303 |
| with > | 273 | 285 | 294 | 279 | 291 | 251 | 292 | 305 |
| with < | 257 | 283 | 282 | 264 | 296 | 272 | 270 | 294 |
| with ≥ | 386 | 354 | 365 | 349 | 363 | 382 | 297 | 308 |
| with ≤ | 345 | 336 | 325 | 334 | 350 | 379 | 312 | 317 |
| the value at the limit | 435 | 310 | 280 | 380 | 413 | 499 | 214 | 310 |
| one unit above | 331 | 254 | 183 | 237 | 332 | 342 | 159 | 208 |
| one unit below | 319 | 253 | 168 | 261 | 337 | 342 | 155 | 219 |
| missing: no layer | 73 | 85 | 84 | 40 | 66 | 160 | 182 | 124 |
| no line | 135 | 140 | 205 | 147 | 188 |  | 197 | 440 |
| differ | 78 | 74 | 137 | 141 | 159 |  | 45 | 209 |
| blank | 149 | 124 | 241 | 219 | 251 |  | 343 | 229 |
| no answer | 62 | 369 | 240 | 119 | 144 | 137 | 295 |  |
| few known of many, and it decides | 69 | 67 | 89 | 49 | 93 |  |  | 68 |

*One unit* beside is the nearest that two fractions a / b and c / d can be: a · d and b · c differ by 1. For `few known of many` at most a quarter of 20 or more years is known, or of 8 or more villages of which one holds.

| Sign | the value at the limit | one unit above | one unit below |
|---|---|---|---|
| = | 765 | 228 | 268 |
| ≠ | 325 | 536 | 562 |
| > | 306 | 527 | 207 |
| < | 304 | 205 | 509 |
| ≥ | 811 | 575 | 259 |
| ≤ | 782 | 258 | 550 |

| Place | Questions |
|---|---|
| `open`, `fails`; a missing figure with `fails` | 1,177, 823; 730 |
| a pattern unknown with `open`: no layer, no line, differ, blank, no answer | 335, 541, 336, 565, 528 |
| a pattern that fails beside an unknown condition; that is unknown beside one that holds | 531; 783 |
| `blank` with `open`: not assessed, not accessed; with `fails` | 42, 54; 31, 31 |
| `stressed` with `open`: not assessed, not accessed; with `fails` | 51, 58; 38, 42 |
| in two or more watersheds, a pattern that holds in all, fails in all, is unknown in all | 491, 777, 569 |
| a pattern of the tehsil; one that holds nowhere and is unknown somewhere | 1,391; 994 |
| no watershed; no pattern | 59; 33 |
| a village in several watersheds; one with a value in no watershed | 486; 600 |
| a list without a village; of 0 and `M` alone; with a village twice | 121; 132; 257 |
| absent: the lists, a layer of values, a column, a column of names | 87, 103, 615, 260 |
| two equal lines; two that differ | 518; 612 |
| a year of `years` exactly at `limit`, one below | 562, 429 |
| a `limit` of `years` beyond 10^14; of 10^16 or -10^16 | 153; 39 |
| 20 columns in `total`, in `years`; 20 conditions | 45, 86; 220 |
| four, five known years for `trend`; exactly at `crit` | 226, 302; 38 |
| `part` with a second number of 0; with none above 0 | 238; 194 |

**The published table.** Each of its eight patterns holds, fails and is unknown in some watershed of at least 224 of 2,000 questions with seed 1, with amounts at the limits and one unit beside.

**Refusals.** `refused` has 89 faults, each alone in at least 22 questions. In `two faults` each of them stands beside faults of the other two names, in at least 20 questions for the seeds 1 to 10. *Argument* and *Size* stand together in 513 questions, *Argument* and *Range* in 1,232, *Size* and *Range* in 255. Among them are an `M` in the place of each argument, of a key, a reason and a sign of a name, and a `W` out of range with nothing else that can be read.

**Large ones.** 5,000 watersheds with 100 patterns of 20 conditions, with `open` and with `fails`; 100,000 watersheds and 100,001 (*Argument*); rows of 1,000 years of which a fifth is known, and of 1,001 (*Size*); lists of 10,000 villages of which one is known, above the limit and at it, and of 10,001 (*Size*); 1,000 figures and 1,001 (*Size*).

## Planted faults

`planted.py` puts 175 faults into the text of `pattern_engine.py`, one at a time: 87 in what is refused and the order of the names, and 88 in the steps. 173 are found with seed 1, by at least 20 of the 2,000 questions of one kind or by one of `large`. The other two change no answer: a third line after two that differ gives the same reason in any case, and a row without a cell is refused before.

## Not tested

- Values of real tehsils. `published` has made-up numbers near the limits.
- More than 5 watersheds, 8 figures or 7 patterns in a question of `patterns`, but for `large`.
- Whether the rule says what CoRE Stack does.
