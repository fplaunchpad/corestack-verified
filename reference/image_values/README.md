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

*Halves.* In `difference` and `soil` an answer on a half occurs with p - q above and below 0 and with the number under the fraction above and below 0, all four together. Smallest case: p = -3 and q = -1 is -2 / -4 = 1/2 and gives 1, and a program that turns the wrong way below 0 gives 0. `modified` has no number under a fraction, so there a half occurs with 2p + 1 below 0. A tanh is never on a half, so `kernel` has the four signs *very near* one. In `band` and `sum` all numbers under a fraction are above 0, and the answer on a half has both signs.

*From -1/2 to 0* means at least -1/2 and below 0. The sum itself can be there with `below` = `none`, when no band is below 0: that is no reason 5. When a band is there, it is one, though the band rounds to 0. *Decides alone*: of two or more tests all others are clear.

*Beyond* and *before* a limit are one stored number away. In an index or a sum `reasons 1 and 3 both hold` says that both hold for the question, and the smaller one is given.

### clear

| Case | Times | Case | Times |
|---|---|---|---|
| tests: 0 | 358 | the part is not allowed and 0 | 118 |
| tests: 1 | 358 | the part is not allowed and above 0 | 900 |
| tests: 2 | 358 | v is allowed and the part is not | 87 |
| tests: 3 | 358 | bit 0 alone is not allowed | 59 |
| tests: 4 | 358 | bit 1 alone is not allowed | 45 |
| reason 0 | 515 | bit 2 alone is not allowed | 63 |
| reason 1 | 470 | bit 3 alone is not allowed | 125 |
| reason 2 | 805 | bit 4 alone is not allowed | 166 |
| v is 0 | 364 | bit 5 alone is not allowed | 39 |
| v is 65,535 | 336 | bit 6 alone is not allowed | 32 |
| the mask is 0 | 210 | bit 7 alone is not allowed | 36 |
| the mask is 65,535 | 351 | bit 8 alone is not allowed | 33 |
| the mask is 16 | 302 | bit 9 alone is not allowed | 28 |
| the mask is 24 | 326 | bit 10 alone is not allowed | 67 |
| the mask is 63 | 292 | bit 11 alone is not allowed | 66 |
| the mask is 31 | 251 | bit 12 alone is not allowed | 32 |
| the mask is 2,072 | 266 | bit 13 alone is not allowed | 28 |
| the mask is 3,072 | 266 | bit 14 alone is not allowed | 37 |
| the mask is 1,031 | 279 | bit 15 alone is not allowed | 30 |
| the length of `allowed` is 1 | 1296 | a missing number before one that is not allowed | 73 |
| the length of `allowed` is 16 | 508 | a missing number after one that is not allowed | 110 |
| an allowed number is 0 | 1245 | one test is passed and one is not | 483 |
| an allowed number is 65,535 | 405 | the first of several tests decides alone, reason 1 | 80 |
| a number twice in `allowed` | 638 | the first of several tests decides alone, reason 2 | 197 |
| an allowed number has a bit that the mask has not | 858 | the second of several tests decides alone, reason 1 | 76 |
| v is M and the mask 0 | 46 | the second of several tests decides alone, reason 2 | 110 |
| the part is allowed and 0 | 603 | the third of several tests decides alone, reason 1 | 64 |
| the part is allowed and above 0 | 754 | the third of several tests decides alone, reason 2 | 69 |
| the part is allowed and not the first in the list | 440 | the fourth of several tests decides alone, reason 1 | 25 |
| the part is allowed and v is not | 672 | the fourth of several tests decides alone, reason 2 | 32 |
| clear, with a bit that the mask has not | 690 |  |  |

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
| a is 1 | 602 | reasons 2 and 3 both hold | 52 |
| a is 1,000,000,000 | 61 | reasons 2 and 4 both hold | 54 |
| b is 1 | 682 | reasons 2 and 5 both hold | 50 |
| b is 1,000,000,000 | 60 | reasons 3 and 4 both hold | 39 |
| x is -1,000,000,000 | 99 | reasons 3 and 5 both hold | 38 |
| x is 1,000,000,000 | 49 | reasons 4 and 5 both hold | 95 |
| lines: 0 | 372 | reason 0 | 308 |
| lines: 1 | 645 | reason 1 | 154 |
| lines: 2 | 390 | reason 2 | 153 |
| lines: 3 | 205 | reason 3 | 77 |
| `forth` | 882 | reason 4 | 153 |
| `back` | 611 | reason 5 | 107 |
| m is 1 | 709 | reason 3 by p | 31 |
| m is 1,000,000,000 | 62 | reason 3 by q | 46 |
| c is -1,000,000,000,000 | 53 | reason 4 by p | 96 |
| c is 1,000,000,000,000 | 50 | reason 4 by q | 96 |
| d is 1 | 404 | reason 5 by p | 52 |
| d is 1,000,000,000 | 62 | reason 5 by q | 55 |
| `unit4` forth | 196 | reason 0, 6 or 7, `below` is `none` | 119 |
| `unit4` back | 65 | reason 0, 6 or 7, `below` is `use` | 313 |
| `unit6` forth | 59 | a band below 0 is used | 190 |
| `unit6` back | 60 | a band with limits is used | 218 |
| `reflect` forth | 348 | reason 5 by a band from -1/2 to 0 | 28 |
| `reflect` back | 52 | the first of several tests decides alone, reason 1 | 37 |
| `heat` forth | 64 | the first of several tests decides alone, reason 2 | 55 |
| `heat` back | 65 | the second of several tests decides alone, reason 1 | 34 |
| `oli` forth | 106 | the second of several tests decides alone, reason 2 | 49 |
| `oli` back | 122 | the third of several tests decides alone, reason 1 | 40 |
| `msi` forth | 104 | the third of several tests decides alone, reason 2 | 47 |
| `msi` back | 107 | reason 6 | 124 |
| lo is -1,000,000,000,000 | 188 | reason 6, `none` | 65 |
| lo is 1,000,000,000,000 | 29 | reason 6, `zero` | 59 |
| hi is -1,000,000,000,000 | 31 | reason 5, and 0 under the fraction | 30 |
| hi is 1,000,000,000,000 | 178 | p is q | 32 |
| under is 1 | 506 | one band is 0 | 36 |
| under is 1,000,000,000 | 59 | the answer is below 0 | 83 |
| lo is hi | 215 | the answer is 0 | 110 |
| no test | 300 | the answer is above 0 | 115 |
| one test | 271 | a half above 0 goes up | 80 |
| several tests | 505 | a half below 0 goes up | 76 |
| four tests | 146 | a half, p - q above 0 and the number under the fraction above 0 | 51 |
| reasons 1 and 2 both hold | 40 | a half, p - q below 0 and the number under the fraction above 0 | 47 |
| reasons 1 and 3 both hold | 38 | a half, p - q above 0 and the number under the fraction below 0 | 29 |
| reasons 1 and 4 both hold | 41 | a half, p - q below 0 and the number under the fraction below 0 | 29 |
| reasons 1 and 5 both hold | 39 | p - q is larger than p + q | 113 |

Refused, 21 times each: *Size*: five tests; no number in `allowed`; 17 numbers in `allowed`; four lines. *Test*: v -1; v 65,536; the mask -1; the mask 65,536; an allowed number -1; an allowed number 65,536. *Value*: x -1,000,000,001; x 1,000,000,001. *Line*: m 0; m 1,000,000,001; c -1,000,000,000,001; c 1,000,000,000,001; d 0; d 1,000,000,001. *Limits*: lo is too small; hi is too large; lo and hi are too large; lo and hi are too small; lo is hi + 1; under 0; under 1,000,000,001. *Scale*: a 0; a 1,000,000,001; b 0; b 1,000,000,001.

Two at once, 21 times each: Size before Test, Size before Value, Size before Line, Size before Limits, Size before Scale, Test before Value, Test before Line, Test before Limits, Test before Scale, Value before Line, Value before Limits, Value before Scale, Line before Limits, Line before Scale, Limits before Scale.

### soil

| Case | Times | Case | Times |
|---|---|---|---|
| a is 1 | 614 | reasons 2 and 3 both hold | 52 |
| a is 1,000,000,000 | 66 | reasons 2 and 4 both hold | 59 |
| b is 1 | 679 | reasons 2 and 5 both hold | 50 |
| b is 1,000,000,000 | 65 | reasons 3 and 4 both hold | 43 |
| x is -1,000,000,000 | 97 | reasons 3 and 5 both hold | 38 |
| x is 1,000,000,000 | 55 | reasons 4 and 5 both hold | 96 |
| lines: 0 | 284 | reason 0 | 307 |
| lines: 1 | 697 | reason 1 | 154 |
| lines: 2 | 370 | reason 2 | 153 |
| lines: 3 | 243 | reason 3 | 77 |
| `forth` | 921 | reason 4 | 152 |
| `back` | 626 | reason 5 | 153 |
| m is 1 | 714 | reason 3 by p | 39 |
| m is 1,000,000,000 | 63 | reason 3 by q | 38 |
| c is -1,000,000,000,000 | 60 | reason 4 by p | 103 |
| c is 1,000,000,000,000 | 52 | reason 4 by q | 97 |
| d is 1 | 400 | reason 5 by p | 70 |
| d is 1,000,000,000 | 69 | reason 5 by q | 89 |
| `unit4` forth | 217 | reason 0, 6 or 7, `below` is `none` | 85 |
| `unit4` back | 70 | reason 0, 6 or 7, `below` is `use` | 302 |
| `unit6` forth | 68 | a band below 0 is used | 197 |
| `unit6` back | 62 | a band with limits is used | 196 |
| `reflect` forth | 353 | reason 5 by a band from -1/2 to 0 | 46 |
| `reflect` back | 59 | the first of several tests decides alone, reason 1 | 38 |
| `heat` forth | 63 | the first of several tests decides alone, reason 2 | 50 |
| `heat` back | 63 | the second of several tests decides alone, reason 1 | 37 |
| `oli` forth | 115 | the second of several tests decides alone, reason 2 | 53 |
| `oli` back | 115 | the third of several tests decides alone, reason 1 | 37 |
| `msi` forth | 114 | the third of several tests decides alone, reason 2 | 50 |
| `msi` back | 102 | reason 6 | 80 |
| lo is -1,000,000,000,000 | 191 | reason 6, `none` | 43 |
| lo is 1,000,000,000,000 | 27 | reason 6, `zero` | 37 |
| hi is -1,000,000,000,000 | 34 | reason 5, and 0 under the fraction | 74 |
| hi is 1,000,000,000,000 | 172 | p is q | 30 |
| under is 1 | 505 | one band is 0 | 27 |
| under is 1,000,000,000 | 63 | the answer is below 0 | 63 |
| lo is hi | 217 | the answer is 0 | 125 |
| no test | 314 | the answer is above 0 | 119 |
| one test | 245 | a half above 0 goes up | 78 |
| several tests | 517 | a half below 0 goes up | 77 |
| four tests | 149 | a half, p - q above 0 and the number under the fraction above 0 | 49 |
| reasons 1 and 2 both hold | 40 | a half, p - q below 0 and the number under the fraction above 0 | 48 |
| reasons 1 and 3 both hold | 38 | a half, p - q above 0 and the number under the fraction below 0 | 29 |
| reasons 1 and 4 both hold | 46 | a half, p - q below 0 and the number under the fraction below 0 | 29 |
| reasons 1 and 5 both hold | 38 | p - q is larger than p + q | 63 |

Refused, 21 times each: *Size*: five tests; no number in `allowed`; 17 numbers in `allowed`; four lines. *Test*: v -1; v 65,536; the mask -1; the mask 65,536; an allowed number -1; an allowed number 65,536. *Value*: x -1,000,000,001; x 1,000,000,001. *Line*: m 0; m 1,000,000,001; c -1,000,000,000,001; c 1,000,000,000,001; d 0; d 1,000,000,001. *Limits*: lo is too small; hi is too large; lo and hi are too large; lo and hi are too small; lo is hi + 1; under 0; under 1,000,000,001. *Scale*: a 0; a 1,000,000,001; b 0; b 1,000,000,001.

Two at once, 21 times each: Size before Test, Size before Value, Size before Line, Size before Limits, Size before Scale, Test before Value, Test before Line, Test before Limits, Test before Scale, Value before Line, Value before Limits, Value before Scale, Line before Limits, Line before Scale, Limits before Scale.

### modified

| Case | Times | Case | Times |
|---|---|---|---|
| a is 1 | 662 | reasons 1 and 5 both hold | 39 |
| a is 1,000,000,000 | 61 | reasons 2 and 3 both hold | 52 |
| b is 1 | 732 | reasons 2 and 4 both hold | 57 |
| b is 1,000,000,000 | 60 | reasons 2 and 5 both hold | 50 |
| x is -1,000,000,000 | 95 | reasons 3 and 4 both hold | 43 |
| x is 1,000,000,000 | 36 | reasons 3 and 5 both hold | 39 |
| lines: 0 | 270 | reasons 4 and 5 both hold | 89 |
| lines: 1 | 732 | reason 0 | 308 |
| lines: 2 | 338 | reason 1 | 154 |
| lines: 3 | 212 | reason 2 | 153 |
| `forth` | 913 | reason 3 | 77 |
| `back` | 601 | reason 4 | 151 |
| m is 1 | 707 | reason 5 | 156 |
| m is 1,000,000,000 | 59 | reason 3 by p | 38 |
| c is -1,000,000,000,000 | 50 | reason 3 by q | 39 |
| c is 1,000,000,000,000 | 54 | reason 4 by p | 94 |
| d is 1 | 384 | reason 4 by q | 94 |
| d is 1,000,000,000 | 58 | reason 5 by p | 49 |
| `unit4` forth | 195 | reason 5 by q | 119 |
| `unit4` back | 56 | reason 0, 6 or 7, `below` is `none` | 84 |
| `unit6` forth | 62 | reason 0, 6 or 7, `below` is `use` | 301 |
| `unit6` back | 57 | a band below 0 is used | 196 |
| `reflect` forth | 330 | a band with limits is used | 196 |
| `reflect` back | 58 | reason 5 by a band from -1/2 to 0 | 50 |
| `heat` forth | 51 | the first of several tests decides alone, reason 1 | 34 |
| `heat` back | 55 | the first of several tests decides alone, reason 2 | 52 |
| `oli` forth | 97 | the second of several tests decides alone, reason 1 | 37 |
| `oli` back | 95 | the second of several tests decides alone, reason 2 | 49 |
| `msi` forth | 124 | the third of several tests decides alone, reason 1 | 39 |
| `msi` back | 115 | the third of several tests decides alone, reason 2 | 46 |
| lo is -1,000,000,000,000 | 185 | the answer is below 0 | 125 |
| lo is 1,000,000,000,000 | 31 | the answer is 0 | 67 |
| hi is -1,000,000,000,000 | 25 | the answer is above 0 | 116 |
| hi is 1,000,000,000,000 | 191 | a half above 0 goes up | 47 |
| under is 1 | 491 | a half below 0 goes up | 106 |
| under is 1,000,000,000 | 55 | a half, and 2p + 1 is below 0 | 76 |
| lo is hi | 203 | reason 7 | 77 |
| no test | 270 | reason 5, and below 0 under the root | 106 |
| one test | 264 | the root is 0 | 22 |
| several tests | 542 | the root is a fraction | 144 |
| four tests | 143 | the root is no fraction | 142 |
| reasons 1 and 2 both hold | 40 | beside a half, above it | 38 |
| reasons 1 and 3 both hold | 38 | beside a half, below it | 30 |
| reasons 1 and 4 both hold | 44 |  |  |

Refused, 21 times each: *Size*: five tests; no number in `allowed`; 17 numbers in `allowed`; four lines. *Test*: v -1; v 65,536; the mask -1; the mask 65,536; an allowed number -1; an allowed number 65,536. *Value*: x -1,000,000,001; x 1,000,000,001. *Line*: m 0; m 1,000,000,001; c -1,000,000,000,001; c 1,000,000,000,001; d 0; d 1,000,000,001. *Limits*: lo is too small; hi is too large; lo and hi are too large; lo and hi are too small; lo is hi + 1; under 0; under 1,000,000,001. *Scale*: a 0; a 1,000,000,001; b 0; b 1,000,000,001.

Two at once, 21 times each: Size before Test, Size before Value, Size before Line, Size before Limits, Size before Scale, Test before Value, Test before Line, Test before Limits, Test before Scale, Value before Line, Value before Limits, Value before Scale, Line before Limits, Line before Scale, Limits before Scale.

### kernel

| Case | Times | Case | Times |
|---|---|---|---|
| a is 1 | 486 | reasons 3 and 4 both hold | 42 |
| a is 1,000,000,000 | 63 | reasons 3 and 5 both hold | 38 |
| b is 1 | 516 | reasons 4 and 5 both hold | 93 |
| b is 1,000,000,000 | 44 | reason 0 | 313 |
| x is -1,000,000,000 | 90 | reason 1 | 154 |
| x is 1,000,000,000 | 58 | reason 2 | 153 |
| lines: 0 | 371 | reason 3 | 77 |
| lines: 1 | 695 | reason 4 | 147 |
| lines: 2 | 372 | reason 5 | 117 |
| lines: 3 | 188 | reason 3 by p | 33 |
| `forth` | 874 | reason 3 by q | 44 |
| `back` | 600 | reason 4 by p | 96 |
| m is 1 | 730 | reason 4 by q | 95 |
| m is 1,000,000,000 | 61 | reason 5 by p | 56 |
| c is -1,000,000,000,000 | 53 | reason 5 by q | 62 |
| c is 1,000,000,000,000 | 54 | reason 0, 6 or 7, `below` is `none` | 105 |
| d is 1 | 464 | reason 0, 6 or 7, `below` is `use` | 323 |
| d is 1,000,000,000 | 64 | a band below 0 is used | 180 |
| `unit4` forth | 184 | a band with limits is used | 223 |
| `unit4` back | 48 | reason 5 by a band from -1/2 to 0 | 32 |
| `unit6` forth | 51 | the first of several tests decides alone, reason 1 | 36 |
| `unit6` back | 53 | the first of several tests decides alone, reason 2 | 51 |
| `reflect` forth | 337 | the second of several tests decides alone, reason 1 | 36 |
| `reflect` back | 48 | the second of several tests decides alone, reason 2 | 47 |
| `heat` forth | 63 | the third of several tests decides alone, reason 1 | 38 |
| `heat` back | 60 | the third of several tests decides alone, reason 2 | 53 |
| `oli` forth | 104 | reason 6 | 115 |
| `oli` back | 102 | reason 6, `none` | 59 |
| `msi` forth | 104 | reason 6, `zero` | 56 |
| `msi` back | 109 | reason 5, and 0 under the fraction | 39 |
| lo is -1,000,000,000,000 | 191 | p is q | 39 |
| lo is 1,000,000,000,000 | 37 | one band is 0 | 40 |
| hi is -1,000,000,000,000 | 26 | D is 0 | 39 |
| hi is 1,000,000,000,000 | 195 | D is 1 or -1 | 40 |
| under is 1 | 522 | D is above 1 | 59 |
| under is 1,000,000,000 | 58 | D is below -1 | 36 |
| lo is hi | 229 | D is between 0 and 1 | 62 |
| no test | 274 | D is between -1 and 0 | 77 |
| one test | 300 | D² is above 128 | 28 |
| several tests | 502 | reason 8 is allowed | 47 |
| four tests | 148 | from 10^-30 to 10^-20 beside a half | 32 |
| reasons 1 and 2 both hold | 40 | from 10^-20 to 10^-14 beside a half | 133 |
| reasons 1 and 3 both hold | 38 | very near a half, above it | 70 |
| reasons 1 and 4 both hold | 40 | very near a half, below it | 63 |
| reasons 1 and 5 both hold | 38 | very near a half, p - q above 0 and the number under the fraction above 0 | 42 |
| reasons 2 and 3 both hold | 52 | very near a half, p - q below 0 and the number under the fraction above 0 | 38 |
| reasons 2 and 4 both hold | 54 | very near a half, p - q above 0 and the number under the fraction below 0 | 27 |
| reasons 2 and 5 both hold | 50 | very near a half, p - q below 0 and the number under the fraction below 0 | 26 |

Refused, 21 times each: *Size*: five tests; no number in `allowed`; 17 numbers in `allowed`; four lines. *Test*: v -1; v 65,536; the mask -1; the mask 65,536; an allowed number -1; an allowed number 65,536. *Value*: x -1,000,000,001; x 1,000,000,001. *Line*: m 0; m 1,000,000,001; c -1,000,000,000,001; c 1,000,000,000,001; d 0; d 1,000,000,001. *Limits*: lo is too small; hi is too large; lo and hi are too large; lo and hi are too small; lo is hi + 1; under 0; under 1,000,000,001. *Scale*: a 0; a 1,000,000,001; b 0; b 1,000,000,001.

Two at once, 21 times each: Size before Test, Size before Value, Size before Line, Size before Limits, Size before Scale, Test before Value, Test before Line, Test before Limits, Test before Scale, Value before Line, Value before Limits, Value before Scale, Line before Limits, Line before Scale, Limits before Scale.

### sum

| Case | Times | Case | Times |
|---|---|---|---|
| a is 1 | 451 | reasons 3 and 5 both hold | 57 |
| a is 1,000,000,000 | 67 | reasons 4 and 5 both hold | 54 |
| b is 1 | 550 | reason 0 | 294 |
| b is 1,000,000,000 | 37 | reason 1 | 98 |
| x is -1,000,000,000 | 143 | reason 2 | 98 |
| x is 1,000,000,000 | 96 | reason 3 | 84 |
| lines: 0 | 483 | reason 4 | 104 |
| lines: 1 | 646 | reason 5 | 104 |
| lines: 2 | 134 | a band below 0 is used | 92 |
| lines: 3 | 217 | a band with limits is used | 108 |
| `forth` | 652 | reason 5 by a band from -1/2 to 0 | 68 |
| `back` | 530 | the first of several tests decides alone, reason 1 | 24 |
| m is 1 | 551 | the first of several tests decides alone, reason 2 | 35 |
| m is 1,000,000,000 | 71 | the second of several tests decides alone, reason 1 | 22 |
| c is -1,000,000,000,000 | 97 | the second of several tests decides alone, reason 2 | 29 |
| c is 1,000,000,000,000 | 81 | the third of several tests decides alone, reason 1 | 24 |
| d is 1 | 369 | the third of several tests decides alone, reason 2 | 30 |
| d is 1,000,000,000 | 97 | bands: 1 | 103 |
| `unit4` forth | 87 | bands: 2 | 90 |
| `unit4` back | 85 | bands: 3 | 90 |
| `unit6` forth | 97 | bands: 4 | 90 |
| `unit6` back | 97 | bands: 5 | 139 |
| `reflect` forth | 358 | bands: 6 | 90 |
| `reflect` back | 94 | bands: 7 | 90 |
| `heat` forth | 85 | bands: 8 | 90 |
| `heat` back | 91 | plus is -1,000,000,000,000 | 61 |
| `oli` forth | 100 | plus is 1,000,000,000,000 | 80 |
| `oli` back | 98 | plus is 0 | 198 |
| `msi` forth | 83 | over is 1 | 265 |
| `msi` back | 91 | over is 1,000,000,000 | 59 |
| lo is -1,000,000,000,000 | 239 | a weight is -1,000,000,000 | 238 |
| lo is 1,000,000,000,000 | 31 | a weight is 1,000,000,000 | 231 |
| hi is -1,000,000,000,000 | 30 | a weight is 0 | 367 |
| hi is 1,000,000,000,000 | 245 | a band of weight 0 is missing | 82 |
| under is 1 | 388 | a band with reason 4 stands before one with 3 | 31 |
| under is 1,000,000,000 | 44 | a band with reason 5 stands before one with 3 | 39 |
| lo is hi | 173 | a band with reason 5 stands before one with 4 | 49 |
| no test | 185 | the first band without a value is the first | 68 |
| one test | 249 | the first band without a value is in the middle | 123 |
| several tests | 348 | the first band without a value is the last | 61 |
| four tests | 97 | a half above 0 goes up | 44 |
| reasons 1 and 2 both hold | 26 | a half below 0 goes up | 39 |
| reasons 1 and 3 both hold | 24 | the answer is below 0 | 54 |
| reasons 1 and 4 both hold | 25 | the answer is 0 | 64 |
| reasons 1 and 5 both hold | 27 | the answer is above 0 | 176 |
| reasons 2 and 3 both hold | 34 | the answer is beyond 64 bits | 52 |
| reasons 2 and 4 both hold | 34 | the answer is more than 10^54 | 30 |
| reasons 2 and 5 both hold | 37 | the sum is from -1/2 to 0, `below` is `none` | 50 |
| reasons 3 and 4 both hold | 37 | the sum is -1/2 and gives 0, `below` is `none` | 23 |

Refused, 21 times each: *Size*: five tests; no number in `allowed`; 17 numbers in `allowed`; four lines; no band; nine bands. *Test*: v -1; v 65,536; the mask -1; the mask 65,536; an allowed number -1; an allowed number 65,536. *Value*: x -1,000,000,001; x 1,000,000,001. *Line*: m 0; m 1,000,000,001; c -1,000,000,000,001; c 1,000,000,000,001; d 0; d 1,000,000,001. *Limits*: lo is too small; hi is too large; lo and hi are too large; lo and hi are too small; lo is hi + 1; under 0; under 1,000,000,001. *Weight*: a weight -1,000,000,001; a weight 1,000,000,001; plus -1,000,000,000,001; plus 1,000,000,000,001; over 0; over 1,000,000,001. *Scale*: a 0; a 1,000,000,001; b 0; b 1,000,000,001.

Two at once, 21 times each: Size before Test, Size before Value, Size before Line, Size before Limits, Size before Weight, Size before Scale, Test before Value, Test before Line, Test before Limits, Test before Weight, Test before Scale, Value before Line, Value before Limits, Value before Weight, Value before Scale, Line before Limits, Line before Weight, Line before Scale, Limits before Weight, Limits before Scale, Weight before Scale.
