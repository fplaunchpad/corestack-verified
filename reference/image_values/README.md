# A plain program for the arithmetic of one image

It follows the words of `experiments/coverage/images/rule_5.md` and nothing else: clear by bits (section 2), the value of a band (3), an index of two bands with a root or a tanh (4) and a weighted sum (5). It is a test for other programs: it is not verification and proves nothing. All numbers are whole numbers or exact fractions, and none is a floating-point number.

- `image_values.py`: the rule. `answer(question)` takes any question.
- `examples.py`: the 30 worked examples with their figures, and nine checks of the bounds of the tanh. 66 checks, all agree.
- `made_up.py [SEED [COUNT [KIND]]]`: made-up questions, and how often they reach each case. The kinds are `clear`, `band`, `sum`, and `difference`, `soil`, `modified` and `kernel` for the question `index`. It ends with an error when a case is too seldom, or when an answer is not the one it works out itself. 2,000 questions of each kind take about 2 seconds.
- `made_up.py SEED COUNT KIND --write`: the same questions with their answers as text, in the form below.

Run in this folder with `../../.tools/venv/bin/python`. Only the standard library is used, and no code of other folders.

**For a comparison.** `made_up.made(kind, seed, count)` gives `(question, cases, answer)`, all from `made_up.py` alone, which does not import `image_values.py` for it. `made_up.questions(kind, seed, count, answer)` gives `(question, answer(question), cases)` for any function `answer`, and compares nothing. The answers of `made_up.py` come another way: the lines of a band are put together to one, the root is a whole-number root between two neighbours, and the tanh is a continued fraction. Both programs have one author, so a wrong reading of the words would be in both.

## The tanh, and reason 8

`image_values.py` bounds e^(2 · D²) from below and above in whole numbers of 2^-128, by its series after nine halvings, and makes the bounds closer until they decide. So it always gives k, and **never gives reason 8**. Another program may give `M` with reason 8 where some k + 1/2 is within 10^-30 of tanh(D²) · a / b. `may_be_undecided(question)` says whether that is so, and in `made_up.py` such a question has the case `reason 8 is allowed`. Anywhere else reason 8 is a fault.

## The form of a question and of an answer

One line of JSON for each question: a list of two objects, the question and its answer. Every number is a whole number without a point or an exponent. **An answer can be far beyond 64 bits** (more than 10^54 in a sum), so it has to be read as a whole number of any length. Missing (`M`) is `null`. Words are in double quotes and are those of the rule. The members of an object are found by their names. Their order says nothing. The order of a list does.

```
[{"question": "clear", "tests": [[8, 24, [0]], [null, 2072, [0]]]}, {"reason": 1, "parts": [8, null]}]
[{"question": "band", "x": 20000, "lines": [["forth", 275, -2000000, 10000000]], "limits": [0, 1, 1], "a": 1000000, "b": 1}, {"value": 350000, "reason": 0}]
[{"question": "index", "tests": [[64, 63, [0]]], "p": [20000, [["forth", 275, -2000000, 10000000]], [0, 1, 1]], "q": [9000, [["forth", 275, -2000000, 10000000]], "none"], "kind": "kernel", "below": "none", "zero": "none", "a": 1000000, "b": 1}, {"answer": 522033, "reason": 0}]
[{"question": "sum", "tests": [], "bands": [[-2, 5, [], "none"], [0, null, [], "none"]], "plus": 1, "over": 2, "below": "use", "a": 1, "b": 1}, {"answer": null, "reason": 3}]
[{"question": "band", "x": 1, "lines": [["back", 0, 0, 1]], "limits": "none", "a": 1, "b": 1}, {"refused": "Line"}]
```

A question that is refused has the answer `{"refused": NAME}` and nothing else.

| `question` | Members of the question | Members of the answer | NAME |
|---|---|---|---|
| `clear` | `tests` | `reason`: 0, 1 or 2; `parts`: a number or `null` for each test | `Size`, `Test` |
| `band` | `x`, `lines`, `limits`, `a`, `b` | `value`: a number or `null`; `reason`: 0, 3 or 4 | `Size`, `Value`, `Line`, `Limits`, `Scale` |
| `index` | `tests`; `p`, `q`: each `[x, lines, limits]`; `kind`: `difference`, `soil`, `modified` or `kernel`; `below`: `none` or `use`; `zero`: `none` or `zero`; `a`, `b` | `answer`: a number or `null`; `reason`: 0 to 8 | `Size`, `Test`, `Value`, `Line`, `Limits`, `Scale` |
| `sum` | `tests`; `bands`: a list of `[w, x, lines, limits]`; `plus`, `over`; `below`; `a`, `b` | `answer`: a number or `null`; `reason`: 0 to 5 | all seven |

- `tests`: a list of `[v, mask, allowed]`, `v` a number or `null`, `allowed` a list of numbers.
- `x`: a number or `null`.
- `lines`: a list of `[way, m, c, d]`, `way` `forth` or `back`.
- `limits`: `"none"` or `[lo, hi, under]`.

A word that is no choice stops the program with `ValueError`. `made_up.py` asks none.

## Where the words are wrong

No figure of an answer in the examples is wrong. Two sentences are:

1. **"The largest value"** (example 29): "10^9 with three lines `back` of 1, 0, 10^9 is 10^36, and with `a` = 10^9 the answer is 10^45". The two figures are right for these lines, but they are not the largest. Smallest case: `c` = -1 in place of 0 in the three lines gives 10^36 + 10^18 + 10^9 + 1. With `c` = -10^12 it is 1,000,001,000,000,001,000,000,001,000,000,000,000 for one band, and that times 10^9 with `a` = 10^9. A sum of eight such bands with weights of 10^9 is larger by 8 · 10^9 again, more than 8 · 10^54. This matters to a program that sets the width of its numbers by this sentence.
2. **"One millionth beside the half"** (the heading of example 17). 299, 101 gives 198 / 400 = 0.495, which is five thousandths below the half, and 3, 1 is on it. No case of the example is one millionth beside. The answers 1, 0, 0 are right. Such a case is 2,999,999 and 1,000,001: 0.4999995 gives 0.

## Where the words leave something open

1. **17 numbers in `allowed`, with one of them twice** (section 2). A double "changes nothing", but 17 numbers are refused. Read: entries are counted as they are given, so *Size*. Example 28 has 16 times 0 accepted, which fits both readings.

## What the made-up questions reach

In 2,000 questions of each kind with seed 1 (`made_up.py 1`). Each case occurs at least 20 times for the seeds 1 to 10. The made-up questions run every line of `image_values.py` but four: the one for `ValueError`, the one that raises a guess of the root, and the two that make the bounds of the tanh closer. 128 bits were always enough. With a copy that begins at 8 bits all 2,000 answers of `kernel` were the same.

*Beyond* and *before* a limit are one stored number away. In an index or a sum `reasons 1 and 3 both hold` says that both hold for the question, and the smaller one is given.

### clear

| Case | Times | Case | Times |
|---|---|---|---|
| tests: 0 | 358 | the part is allowed and above 0 | 700 |
| tests: 1 | 358 | the part is allowed and not the first in the list | 375 |
| tests: 2 | 358 | the part is allowed and v is not | 619 |
| tests: 3 | 358 | clear, with a bit that the mask has not | 636 |
| tests: 4 | 358 | the part is not allowed and 0 | 143 |
| reason 0 | 538 | the part is not allowed and above 0 | 1001 |
| reason 1 | 466 | v is allowed and the part is not | 114 |
| reason 2 | 786 | bit 0 alone is not allowed | 65 |
| v is 0 | 340 | bit 1 alone is not allowed | 61 |
| v is 65,535 | 322 | bit 2 alone is not allowed | 78 |
| the mask is 0 | 184 | bit 3 alone is not allowed | 158 |
| the mask is 65,535 | 357 | bit 4 alone is not allowed | 200 |
| the mask is 16 | 287 | bit 5 alone is not allowed | 42 |
| the mask is 24 | 352 | bit 6 alone is not allowed | 36 |
| the mask is 63 | 293 | bit 7 alone is not allowed | 36 |
| the mask is 31 | 247 | bit 8 alone is not allowed | 33 |
| the mask is 2,072 | 269 | bit 9 alone is not allowed | 34 |
| the mask is 3,072 | 282 | bit 10 alone is not allowed | 83 |
| the mask is 1,031 | 283 | bit 11 alone is not allowed | 83 |
| the length of `allowed` is 1 | 1298 | bit 12 alone is not allowed | 35 |
| the length of `allowed` is 16 | 511 | bit 13 alone is not allowed | 31 |
| an allowed number is 0 | 1248 | bit 14 alone is not allowed | 39 |
| an allowed number is 65,535 | 403 | bit 15 alone is not allowed | 28 |
| a number twice in `allowed` | 629 | a missing number before one that is not allowed | 144 |
| an allowed number has a bit that the mask has not | 891 | a missing number after one that is not allowed | 177 |
| v is M and the mask 0 | 53 | one test is passed and one is not | 456 |
| the part is allowed and 0 | 535 |  |  |

Refused, 21 times each: *Size*: five tests; no number in `allowed`; 17 numbers in `allowed`. *Test*: v -1; v 65,536; the mask -1; the mask 65,536; an allowed number -1; an allowed number 65,536.

Two at once, 21 times each: Size before Test.

### band

| Case | Times | Case | Times |
|---|---|---|---|
| a is 1 | 758 | hi is 1,000,000,000,000 | 236 |
| a is 1,000,000,000 | 76 | under is 1 | 674 |
| b is 1 | 883 | under is 1,000,000,000 | 217 |
| b is 1,000,000,000 | 75 | lo is hi | 199 |
| x is -1,000,000,000 | 142 | reason 0, without limits | 418 |
| x is 1,000,000,000 | 131 | reason 0, with limits | 268 |
| lines: 0 | 178 | reason 3, without limits | 50 |
| lines: 1 | 486 | reason 3, with limits | 121 |
| lines: 2 | 224 | reason 4, with limits | 513 |
| lines: 3 | 482 | the first two lines are `forth` and `forth` | 187 |
| `forth` | 894 | the first two lines are `forth` and `back` | 147 |
| `back` | 793 | the first two lines are `back` and `forth` | 185 |
| m is 1 | 669 | the first two lines are `back` and `back` | 187 |
| m is 1,000,000,000 | 109 | x is 0 | 134 |
| c is -1,000,000,000,000 | 118 | a line there and back again | 239 |
| c is 1,000,000,000,000 | 123 | the value is below lo | 255 |
| d is 1 | 387 | the value is above hi | 258 |
| d is 1,000,000,000 | 200 | the value is inside | 268 |
| `unit4` forth | 97 | the value is lo | 39 |
| `unit4` back | 111 | the value is hi | 42 |
| `unit6` forth | 95 | one stored number beyond lo | 71 |
| `unit6` back | 75 | one stored number beyond hi | 71 |
| `reflect` forth | 266 | the last stored number before lo | 85 |
| `reflect` back | 90 | the last stored number before hi | 89 |
| `heat` forth | 96 | a half above 0 goes up | 45 |
| `heat` back | 90 | a half below 0 goes up | 40 |
| `oli` forth | 80 | the answer is below 0 | 200 |
| `oli` back | 100 | the answer is 0 | 134 |
| `msi` forth | 90 | the answer is above 0 | 352 |
| `msi` back | 74 | the answer is beyond 64 bits | 91 |
| lo is -1,000,000,000,000 | 232 | the value is 10^36 or more | 59 |
| lo is 1,000,000,000,000 | 56 | the value is more than 10^36, with c that is not 0 | 38 |
| hi is -1,000,000,000,000 | 31 |  |  |

Refused, 21 times each: *Size*: four lines. *Value*: x -1,000,000,001; x 1,000,000,001. *Line*: m 0; m 1,000,000,001; c -1,000,000,000,001; c 1,000,000,000,001; d 0; d 1,000,000,001. *Limits*: lo is too small; hi is too large; lo and hi are too large; lo and hi are too small; lo is hi + 1; under 0; under 1,000,000,001. *Scale*: a 0; a 1,000,000,001; b 0; b 1,000,000,001.

Two at once, 21 times each: Size before Value, Size before Line, Size before Limits, Size before Scale, Value before Line, Value before Limits, Value before Scale, Line before Limits, Line before Scale, Limits before Scale.

### difference

| Case | Times | Case | Times |
|---|---|---|---|
| a is 1 | 575 | four tests | 106 |
| a is 1,000,000,000 | 63 | reasons 1 and 2 both hold | 42 |
| b is 1 | 674 | reasons 1 and 3 both hold | 42 |
| b is 1,000,000,000 | 74 | reasons 1 and 4 both hold | 47 |
| x is -1,000,000,000 | 122 | reasons 1 and 5 both hold | 43 |
| x is 1,000,000,000 | 55 | reasons 2 and 3 both hold | 56 |
| lines: 0 | 405 | reasons 2 and 4 both hold | 62 |
| lines: 1 | 626 | reasons 2 and 5 both hold | 55 |
| lines: 2 | 412 | reasons 3 and 4 both hold | 47 |
| lines: 3 | 174 | reasons 3 and 5 both hold | 43 |
| `forth` | 857 | reasons 4 and 5 both hold | 104 |
| `back` | 587 | reason 0 | 256 |
| m is 1 | 656 | reason 1 | 165 |
| m is 1,000,000,000 | 62 | reason 2 | 165 |
| c is -1,000,000,000,000 | 50 | reason 3 | 83 |
| c is 1,000,000,000,000 | 52 | reason 4 | 157 |
| d is 1 | 362 | reason 5 | 115 |
| d is 1,000,000,000 | 63 | reason 3 by p | 47 |
| `unit4` forth | 193 | reason 3 by q | 36 |
| `unit4` back | 66 | reason 4 by p | 97 |
| `unit6` forth | 62 | reason 4 by q | 108 |
| `unit6` back | 57 | reason 5 by p | 69 |
| `reflect` forth | 363 | reason 5 by q | 46 |
| `reflect` back | 59 | reason 0, 6 or 7, `below` is `none` | 137 |
| `heat` forth | 65 | reason 0, 6 or 7, `below` is `use` | 254 |
| `heat` back | 53 | a band below 0 is used | 142 |
| `oli` forth | 109 | a band with limits is used | 159 |
| `oli` back | 123 | reason 6 | 135 |
| `msi` forth | 119 | reason 6, `none` | 66 |
| `msi` back | 119 | reason 6, `zero` | 69 |
| lo is -1,000,000,000,000 | 190 | reason 5, and 0 under the fraction | 31 |
| lo is 1,000,000,000,000 | 25 | p is q | 30 |
| hi is -1,000,000,000,000 | 34 | one band is 0 | 34 |
| hi is 1,000,000,000,000 | 148 | the answer is below 0 | 63 |
| under is 1 | 491 | the answer is 0 | 86 |
| under is 1,000,000,000 | 63 | the answer is above 0 | 107 |
| lo is hi | 212 | a half above 0 goes up | 57 |
| no test | 274 | a half below 0 goes up | 28 |
| one test | 367 | p - q is larger than p + q | 83 |
| several tests | 435 |  |  |

Refused, 21 times each: *Size*: five tests; no number in `allowed`; 17 numbers in `allowed`; four lines. *Test*: v -1; v 65,536; the mask -1; the mask 65,536; an allowed number -1; an allowed number 65,536. *Value*: x -1,000,000,001; x 1,000,000,001. *Line*: m 0; m 1,000,000,001; c -1,000,000,000,001; c 1,000,000,000,001; d 0; d 1,000,000,001. *Limits*: lo is too small; hi is too large; lo and hi are too large; lo and hi are too small; lo is hi + 1; under 0; under 1,000,000,001. *Scale*: a 0; a 1,000,000,001; b 0; b 1,000,000,001.

Two at once, 21 times each: Size before Test, Size before Value, Size before Line, Size before Limits, Size before Scale, Test before Value, Test before Line, Test before Limits, Test before Scale, Value before Line, Value before Limits, Value before Scale, Line before Limits, Line before Scale, Limits before Scale.

### soil

| Case | Times | Case | Times |
|---|---|---|---|
| a is 1 | 592 | four tests | 107 |
| a is 1,000,000,000 | 68 | reasons 1 and 2 both hold | 42 |
| b is 1 | 675 | reasons 1 and 3 both hold | 42 |
| b is 1,000,000,000 | 68 | reasons 1 and 4 both hold | 45 |
| x is -1,000,000,000 | 110 | reasons 1 and 5 both hold | 40 |
| x is 1,000,000,000 | 55 | reasons 2 and 3 both hold | 56 |
| lines: 0 | 334 | reasons 2 and 4 both hold | 61 |
| lines: 1 | 666 | reasons 2 and 5 both hold | 54 |
| lines: 2 | 391 | reasons 3 and 4 both hold | 50 |
| lines: 3 | 191 | reasons 3 and 5 both hold | 41 |
| `forth` | 919 | reasons 4 and 5 both hold | 96 |
| `back` | 588 | reason 0 | 251 |
| m is 1 | 656 | reason 1 | 165 |
| m is 1,000,000,000 | 71 | reason 2 | 165 |
| c is -1,000,000,000,000 | 64 | reason 3 | 83 |
| c is 1,000,000,000,000 | 60 | reason 4 | 162 |
| d is 1 | 363 | reason 5 | 148 |
| d is 1,000,000,000 | 69 | reason 3 by p | 45 |
| `unit4` forth | 221 | reason 3 by q | 38 |
| `unit4` back | 59 | reason 4 by p | 108 |
| `unit6` forth | 53 | reason 4 by q | 106 |
| `unit6` back | 51 | reason 5 by p | 67 |
| `reflect` forth | 372 | reason 5 by q | 84 |
| `reflect` back | 53 | reason 0, 6 or 7, `below` is `none` | 80 |
| `heat` forth | 58 | reason 0, 6 or 7, `below` is `use` | 273 |
| `heat` back | 57 | a band below 0 is used | 169 |
| `oli` forth | 114 | a band with limits is used | 157 |
| `oli` back | 109 | reason 6 | 102 |
| `msi` forth | 123 | reason 6, `none` | 57 |
| `msi` back | 111 | reason 6, `zero` | 45 |
| lo is -1,000,000,000,000 | 165 | reason 5, and 0 under the fraction | 64 |
| lo is 1,000,000,000,000 | 42 | p is q | 20 |
| hi is -1,000,000,000,000 | 23 | one band is 0 | 37 |
| hi is 1,000,000,000,000 | 178 | the answer is below 0 | 50 |
| under is 1 | 473 | the answer is 0 | 103 |
| under is 1,000,000,000 | 66 | the answer is above 0 | 98 |
| lo is hi | 220 | a half above 0 goes up | 40 |
| no test | 273 | a half below 0 goes up | 45 |
| one test | 366 | p - q is larger than p + q | 50 |
| several tests | 437 |  |  |

Refused, 21 times each: *Size*: five tests; no number in `allowed`; 17 numbers in `allowed`; four lines. *Test*: v -1; v 65,536; the mask -1; the mask 65,536; an allowed number -1; an allowed number 65,536. *Value*: x -1,000,000,001; x 1,000,000,001. *Line*: m 0; m 1,000,000,001; c -1,000,000,000,001; c 1,000,000,000,001; d 0; d 1,000,000,001. *Limits*: lo is too small; hi is too large; lo and hi are too large; lo and hi are too small; lo is hi + 1; under 0; under 1,000,000,001. *Scale*: a 0; a 1,000,000,001; b 0; b 1,000,000,001.

Two at once, 21 times each: Size before Test, Size before Value, Size before Line, Size before Limits, Size before Scale, Test before Value, Test before Line, Test before Limits, Test before Scale, Value before Line, Value before Limits, Value before Scale, Line before Limits, Line before Scale, Limits before Scale.

### modified

| Case | Times | Case | Times |
|---|---|---|---|
| a is 1 | 631 | four tests | 103 |
| a is 1,000,000,000 | 66 | reasons 1 and 2 both hold | 42 |
| b is 1 | 710 | reasons 1 and 3 both hold | 42 |
| b is 1,000,000,000 | 67 | reasons 1 and 4 both hold | 43 |
| x is -1,000,000,000 | 110 | reasons 1 and 5 both hold | 40 |
| x is 1,000,000,000 | 47 | reasons 2 and 3 both hold | 56 |
| lines: 0 | 295 | reasons 2 and 4 both hold | 58 |
| lines: 1 | 679 | reasons 2 and 5 both hold | 54 |
| lines: 2 | 366 | reasons 3 and 4 both hold | 47 |
| lines: 3 | 216 | reasons 3 and 5 both hold | 41 |
| `forth` | 888 | reasons 4 and 5 both hold | 97 |
| `back` | 606 | reason 0 | 253 |
| m is 1 | 623 | reason 1 | 165 |
| m is 1,000,000,000 | 71 | reason 2 | 165 |
| c is -1,000,000,000,000 | 55 | reason 3 | 83 |
| c is 1,000,000,000,000 | 54 | reason 4 | 159 |
| d is 1 | 360 | reason 5 | 142 |
| d is 1,000,000,000 | 71 | reason 3 by p | 41 |
| `unit4` forth | 194 | reason 3 by q | 42 |
| `unit4` back | 55 | reason 4 by p | 92 |
| `unit6` forth | 68 | reason 4 by q | 107 |
| `unit6` back | 53 | reason 5 by p | 47 |
| `reflect` forth | 391 | reason 5 by q | 105 |
| `reflect` back | 64 | reason 0, 6 or 7, `below` is `none` | 96 |
| `heat` forth | 45 | reason 0, 6 or 7, `below` is `use` | 266 |
| `heat` back | 54 | a band below 0 is used | 155 |
| `oli` forth | 106 | a band with limits is used | 163 |
| `oli` back | 121 | the answer is below 0 | 71 |
| `msi` forth | 118 | the answer is 0 | 62 |
| `msi` back | 101 | the answer is above 0 | 120 |
| lo is -1,000,000,000,000 | 184 | a half above 0 goes up | 55 |
| lo is 1,000,000,000,000 | 30 | a half below 0 goes up | 28 |
| hi is -1,000,000,000,000 | 33 | reason 7 | 109 |
| hi is 1,000,000,000,000 | 163 | reason 5, and below 0 under the root | 91 |
| under is 1 | 491 | the root is 0 | 24 |
| under is 1,000,000,000 | 66 | the root is a fraction | 79 |
| lo is hi | 221 | the root is no fraction | 150 |
| no test | 271 | beside a half, above it | 32 |
| one test | 372 | beside a half, below it | 42 |
| several tests | 433 |  |  |

Refused, 21 times each: *Size*: five tests; no number in `allowed`; 17 numbers in `allowed`; four lines. *Test*: v -1; v 65,536; the mask -1; the mask 65,536; an allowed number -1; an allowed number 65,536. *Value*: x -1,000,000,001; x 1,000,000,001. *Line*: m 0; m 1,000,000,001; c -1,000,000,000,001; c 1,000,000,000,001; d 0; d 1,000,000,001. *Limits*: lo is too small; hi is too large; lo and hi are too large; lo and hi are too small; lo is hi + 1; under 0; under 1,000,000,001. *Scale*: a 0; a 1,000,000,001; b 0; b 1,000,000,001.

Two at once, 21 times each: Size before Test, Size before Value, Size before Line, Size before Limits, Size before Scale, Test before Value, Test before Line, Test before Limits, Test before Scale, Value before Line, Value before Limits, Value before Scale, Line before Limits, Line before Scale, Limits before Scale.

### kernel

| Case | Times | Case | Times |
|---|---|---|---|
| a is 1 | 509 | reasons 1 and 4 both hold | 46 |
| a is 1,000,000,000 | 69 | reasons 1 and 5 both hold | 40 |
| b is 1 | 551 | reasons 2 and 3 both hold | 56 |
| b is 1,000,000,000 | 51 | reasons 2 and 4 both hold | 62 |
| x is -1,000,000,000 | 111 | reasons 2 and 5 both hold | 54 |
| x is 1,000,000,000 | 46 | reasons 3 and 4 both hold | 48 |
| lines: 0 | 359 | reasons 3 and 5 both hold | 41 |
| lines: 1 | 663 | reasons 4 and 5 both hold | 96 |
| lines: 2 | 400 | reason 0 | 253 |
| lines: 3 | 200 | reason 1 | 165 |
| `forth` | 905 | reason 2 | 165 |
| `back` | 590 | reason 3 | 83 |
| m is 1 | 703 | reason 4 | 160 |
| m is 1,000,000,000 | 63 | reason 5 | 117 |
| c is -1,000,000,000,000 | 51 | reason 3 by p | 44 |
| c is 1,000,000,000,000 | 59 | reason 3 by q | 39 |
| d is 1 | 422 | reason 4 by p | 114 |
| d is 1,000,000,000 | 66 | reason 4 by q | 94 |
| `unit4` forth | 191 | reason 5 by p | 61 |
| `unit4` back | 51 | reason 5 by q | 56 |
| `unit6` forth | 55 | reason 0, 6 or 7, `below` is `none` | 116 |
| `unit6` back | 59 | reason 0, 6 or 7, `below` is `use` | 270 |
| `reflect` forth | 394 | a band below 0 is used | 144 |
| `reflect` back | 66 | a band with limits is used | 203 |
| `heat` forth | 71 | reason 6 | 133 |
| `heat` back | 65 | reason 6, `none` | 66 |
| `oli` forth | 107 | reason 6, `zero` | 67 |
| `oli` back | 110 | reason 5, and 0 under the fraction | 33 |
| `msi` forth | 123 | p is q | 43 |
| `msi` back | 98 | one band is 0 | 43 |
| lo is -1,000,000,000,000 | 184 | D is 0 | 43 |
| lo is 1,000,000,000,000 | 38 | D is 1 or -1 | 43 |
| hi is -1,000,000,000,000 | 28 | D is above 1 | 68 |
| hi is 1,000,000,000,000 | 190 | D is below -1 | 36 |
| under is 1 | 524 | D is between 0 and 1 | 25 |
| under is 1,000,000,000 | 69 | D is between -1 and 0 | 38 |
| lo is hi | 248 | D² is above 128 | 32 |
| no test | 298 | reason 8 is allowed | 48 |
| one test | 373 | from 10^-30 to 10^-20 beside a half | 33 |
| several tests | 405 | from 10^-20 to 10^-14 beside a half | 73 |
| four tests | 104 | very near a half, above it | 44 |
| reasons 1 and 2 both hold | 42 | very near a half, below it | 29 |
| reasons 1 and 3 both hold | 42 |  |  |

Refused, 21 times each: *Size*: five tests; no number in `allowed`; 17 numbers in `allowed`; four lines. *Test*: v -1; v 65,536; the mask -1; the mask 65,536; an allowed number -1; an allowed number 65,536. *Value*: x -1,000,000,001; x 1,000,000,001. *Line*: m 0; m 1,000,000,001; c -1,000,000,000,001; c 1,000,000,000,001; d 0; d 1,000,000,001. *Limits*: lo is too small; hi is too large; lo and hi are too large; lo and hi are too small; lo is hi + 1; under 0; under 1,000,000,001. *Scale*: a 0; a 1,000,000,001; b 0; b 1,000,000,001.

Two at once, 21 times each: Size before Test, Size before Value, Size before Line, Size before Limits, Size before Scale, Test before Value, Test before Line, Test before Limits, Test before Scale, Value before Line, Value before Limits, Value before Scale, Line before Limits, Line before Scale, Limits before Scale.

### sum

| Case | Times | Case | Times |
|---|---|---|---|
| a is 1 | 444 | reasons 2 and 3 both hold | 38 |
| a is 1,000,000,000 | 64 | reasons 2 and 4 both hold | 39 |
| b is 1 | 529 | reasons 2 and 5 both hold | 46 |
| b is 1,000,000,000 | 39 | reasons 3 and 4 both hold | 43 |
| x is -1,000,000,000 | 162 | reasons 3 and 5 both hold | 64 |
| x is 1,000,000,000 | 107 | reasons 4 and 5 both hold | 66 |
| lines: 0 | 512 | reason 0 | 283 |
| lines: 1 | 638 | reason 1 | 112 |
| lines: 2 | 121 | reason 2 | 111 |
| lines: 3 | 176 | reason 3 | 97 |
| `forth` | 639 | reason 4 | 116 |
| `back` | 504 | reason 5 | 63 |
| m is 1 | 492 | a band below 0 is used | 102 |
| m is 1,000,000,000 | 80 | a band with limits is used | 88 |
| c is -1,000,000,000,000 | 98 | bands: 1 | 91 |
| c is 1,000,000,000,000 | 90 | bands: 2 | 91 |
| d is 1 | 343 | bands: 3 | 91 |
| d is 1,000,000,000 | 109 | bands: 4 | 91 |
| `unit4` forth | 75 | bands: 5 | 147 |
| `unit4` back | 79 | bands: 6 | 91 |
| `unit6` forth | 78 | bands: 7 | 91 |
| `unit6` back | 88 | bands: 8 | 89 |
| `reflect` forth | 395 | plus is -1,000,000,000,000 | 62 |
| `reflect` back | 86 | plus is 1,000,000,000,000 | 84 |
| `heat` forth | 79 | plus is 0 | 229 |
| `heat` back | 92 | over is 1 | 275 |
| `oli` forth | 63 | over is 1,000,000,000 | 56 |
| `oli` back | 81 | a weight is -1,000,000,000 | 248 |
| `msi` forth | 96 | a weight is 1,000,000,000 | 248 |
| `msi` back | 95 | a weight is 0 | 347 |
| lo is -1,000,000,000,000 | 247 | a band of weight 0 is missing | 84 |
| lo is 1,000,000,000,000 | 36 | a band with reason 4 stands before one with 3 | 30 |
| hi is -1,000,000,000,000 | 31 | a band with reason 5 stands before one with 3 | 40 |
| hi is 1,000,000,000,000 | 260 | a band with reason 5 stands before one with 4 | 51 |
| under is 1 | 359 | the first band without a value is the first | 77 |
| under is 1,000,000,000 | 50 | the first band without a value is in the middle | 109 |
| lo is hi | 168 | the first band without a value is the last | 58 |
| no test | 203 | a half above 0 goes up | 25 |
| one test | 270 | a half below 0 goes up | 37 |
| several tests | 309 | the answer is below 0 | 75 |
| four tests | 75 | the answer is 0 | 37 |
| reasons 1 and 2 both hold | 28 | the answer is above 0 | 171 |
| reasons 1 and 3 both hold | 28 | the answer is beyond 64 bits | 57 |
| reasons 1 and 4 both hold | 31 | the answer is more than 10^54 | 29 |
| reasons 1 and 5 both hold | 39 |  |  |

Refused, 21 times each: *Size*: five tests; no number in `allowed`; 17 numbers in `allowed`; four lines; no band; nine bands. *Test*: v -1; v 65,536; the mask -1; the mask 65,536; an allowed number -1; an allowed number 65,536. *Value*: x -1,000,000,001; x 1,000,000,001. *Line*: m 0; m 1,000,000,001; c -1,000,000,000,001; c 1,000,000,000,001; d 0; d 1,000,000,001. *Limits*: lo is too small; hi is too large; lo and hi are too large; lo and hi are too small; lo is hi + 1; under 0; under 1,000,000,001. *Weight*: a weight -1,000,000,001; a weight 1,000,000,001; plus -1,000,000,000,001; plus 1,000,000,000,001; over 0; over 1,000,000,001. *Scale*: a 0; a 1,000,000,001; b 0; b 1,000,000,001.

Two at once, 21 times each: Size before Test, Size before Value, Size before Line, Size before Limits, Size before Weight, Size before Scale, Test before Value, Test before Line, Test before Limits, Test before Weight, Test before Scale, Value before Line, Value before Limits, Value before Weight, Value before Scale, Line before Limits, Line before Weight, Line before Scale, Limits before Weight, Limits before Scale, Weight before Scale.
