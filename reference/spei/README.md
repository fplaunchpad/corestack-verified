# A plain program for the drought index SPEI

It follows the words of `experiments/coverage/images/rule_8.md`, sections 0, 1 and 5, and nothing else. It is a test for other programs: it is not verification and proves nothing. Only the standard library of Python is used.
Run in this folder with `../../.tools/venv/bin/python`.

- `spei.py`: the rule. `answer(question)` takes any question. `may_be_undecided(question)` gives the same three lists with `true` where the rule allows reason 5.
- `examples.py`: the worked examples 21 to 26, and the bounds against known numbers and against those of `made_up.py`. 42 checks, all agree.
- `made_up.py [SEED [COUNT]]`: made-up questions, and in how many each case occurs. It ends with an error when a case is too seldom, or when an answer is not the one it works out itself. 2,000 questions take about 8 seconds.
- `made_up.py SEED COUNT --write`: the same questions with their answers as text, in the form below.

**For a comparison.** `made_up.made(seed, count)` gives `(question, cases, answer)`, all from `made_up.py` alone. `made_up.questions(seed, count, answer)` gives `(question, answer(question), cases)` for any function `answer`, and compares nothing. `made_up.large(seed)` gives `(name, question, answer)` for four series of 21 to 200 years.

**Reason 5.** Both programs always decide, so reason 5 is in none of their answers. A program that gives it is right where `may_be_undecided` says `true`, with the entry `[null, 5, 0, m]`, and wrong elsewhere. In the 2,000 questions of seed 1 it is allowed for 302 of 255,561 entries.

## The form of a question and of an answer

One line of JSON for each question: a list of two objects, the question and its answer. Every number is a whole number without a point or an exponent. Missing (`M`) is `null`. The members of an object are found by their names. Their order says nothing. The order of a list does.

The first line is shortened: it is example 21.

```
[{"question": "spei", "v": [12Y + 6 numbers or null], "first": 2001, "from": 2001, "to": 2005, "least": 4, "a": 100, "b": 1, "far": 800}, {"one": [[-118, 0, 0, 5], [null, 3, 0, 5], ...], "three": [[-118, 0, 0, 5], ...], "twelve": [[-107, 0, 0, 4], ...]}]
[{"question": "spei", "v": [0, 0, 0, 0, 0, 0], "first": 2001, "from": 2001, "to": 2005, "least": 4, "a": 100, "b": 1, "far": 800}, {"refused": "Size"}]
```

- `v`: the balance of each month, a number or `null`. The first is January of the year `first`, the last a June.
- `first`, `from`, `to`, `least`, `a`, `b`, `far`: numbers.
- The answer: `one` has 12Y entries, January to December of each of the first Y years. `three` has 4Y, March, June, September and December of these years. `twelve` has Y, June of the second year to June of the last one.
- An entry is `[index, reason, cut, m]`. The index is `null` when the reason is not 0, and `cut` is 0 then. `m` is given with each reason.
- A question that is refused has the answer `{"refused": NAME}` and nothing else. NAME is `Size`, `Year`, `Balance`, `Least`, `Scale` or `Far`.

## Two ways

| | `spei.py` | `made_up.py` |
|---|---|---|
| L₁, L₂, L₃ | the sorted list, in fractions | all pairs and all threes, in fractions |
| ln, π, sin | whole numbers with a lower and an upper bound: artanh, Machin, a nested series | decimal numbers of 90 digits: Python's `ln`, Gauss and Legendre, the series |
| N | the series from the middle outwards, between bounds | continued fractions, one near the middle and one far out |
| k | halving over the edges, with more digits until the bounds decide | an estimate of z, then the edges on both sides of it. It stops with an error when E is within 10^-45 of an edge |

The bounds of `spei.py` have an argument in words at each function, no proof. Both programs have one author, so a wrong reading of the words would be in both.

## The words

No sentence was found with two readings that give two answers in the examples. Read as follows:

- January to June of the year after the Y years are in the reference when `to` reaches them, as "as far as the series has them" says. They are not in the lists for K = 1 and 3.
- m is given with every reason.
- An edge beyond those of k from -`far` to `far` + 1 does not allow reason 5, however near E is.

Two figures of section 5 that are no part of the rule are not exact. For `a` = 100 and `far` = 800 there are 1,602 edges, from k = -800 to 801, and not 1,601. Two neighbouring ones are at least 0.01595 apart in Λ, and the smallest distance is 0.015958, so "at least 0.016" holds only when rounded.

## What the made-up questions reach

In 2,000 questions with seed 1, of which 861 are refused. The number is that of the questions with the case. Each case occurs in at least 20 questions for the seeds 1 to 10, and both programs agree on all of these questions. Refused: each fault below 21 times or more, and each two names at once, 21 times.

| Case | Questions |
|---|---|
| Y is 1 | 43 |
| Y is 200 | 41 |
| first is 1 | 205 |
| first is 9,000 | 186 |
| from is 1 | 188 |
| to is 9,999 | 30 |
| least is 4 | 740 |
| least is 200 | 92 |
| a is 1 | 179 |
| a is 1,000 | 161 |
| b is 1 | 889 |
| b is 1,000 | 109 |
| far is 1 | 245 |
| far is the largest that is allowed | 539 |
| a month is -1,000,000,000 | 132 |
| a month is 1,000,000,000 | 88 |
| a month is missing | 311 |
| no month is missing | 828 |
| all months are missing | 27 |
| the reference begins before the series | 135 |
| the reference ends after the series | 115 |
| the reference is before the series | 40 |
| the reference is after the series | 49 |
| the reference is one year | 44 |
| the reference has the last half year | 202 |
| the reference is shorter than the series on both sides | 89 |
| 1 month: reason 0 | 703 |
| 1 month: reason 1 | 307 |
| 1 month: reason 2 | 424 |
| 1 month: reason 3 | 712 |
| 1 month: reason 4 | 154 |
| 3 months: reason 0 | 685 |
| 3 months: reason 1 | 307 |
| 3 months: reason 2 | 436 |
| 3 months: reason 3 | 600 |
| 3 months: reason 4 | 41 |
| 12 months: reason 0 | 402 |
| 12 months: reason 1 | 302 |
| 12 months: reason 2 | 546 |
| 12 months: reason 3 | 29 |
| 12 months: reason 4 | 105 |
| reasons 1 and 2 both hold | 264 |
| reasons 1 and 3 both hold | 180 |
| reasons 1 and 4 both hold | 61 |
| reasons 2 and 3 both hold | 324 |
| reasons 2 and 4 both hold | 151 |
| 3 months: one month is missing, the first | 188 |
| 3 months: one month is missing, the one in the middle | 173 |
| 3 months: one month is missing, the last | 177 |
| 12 months: one month is missing, the first | 51 |
| 12 months: one month is missing, the one between | 227 |
| 12 months: one month is missing, the last | 44 |
| m is `least` | 568 |
| m is one below `least` | 286 |
| m is 0 | 112 |
| 12 months: the first year of the reference has no sum | 827 |
| the sum of the last half year is in the reference and not in the list | 97 |
| 1 month: in the reference | 703 |
| 1 month: outside the reference | 506 |
| 3 months: in the reference | 685 |
| 3 months: outside the reference | 494 |
| 12 months: in the reference | 402 |
| 12 months: outside the reference | 337 |
| 1 month: t is 0 | 334 |
| 1 month: t is above 0 | 322 |
| 1 month: t is below 0 | 319 |
| 3 months: t is 0 | 230 |
| 3 months: t is above 0 | 293 |
| 3 months: t is below 0 | 286 |
| 12 months: t is 0 | 111 |
| 12 months: t is above 0 | 160 |
| 12 months: t is below 0 | 131 |
| t is nearer than 10^-8 to 0, above | 67 |
| t is nearer than 10^-8 to 0, below | 61 |
| t is not 0, and nearer to 0 than a millionth | 216 |
| t is not 0 but below 1/100, and t = 0 would give another entry | 59 |
| t is not 0 but below a millionth, and t = 0 would give another entry | 39 |
| t is nearer than 10^-4 to 1 | 62 |
| t is nearer than 10^-4 to -1 | 55 |
| r is 0, t above 0 | 38 |
| r is 0, t below 0 | 29 |
| r is above 0, t above 0 | 342 |
| r is above 0, t below 0 | 329 |
| r is below 0, t above 0 | 46 |
| r is below 0, t below 0 | 44 |
| r is nearer than 1/100 to 0, above it | 136 |
| r is nearer than 1/100 to 0, below it | 57 |
| a sum of the reference is beyond its own curve | 30 |
| the index is above 0 | 669 |
| the index is below 0 | 671 |
| the index is 0 | 547 |
| cut, as z is infinite, above | 61 |
| cut, as z is infinite, below | 69 |
| cut, and z is a number, above | 201 |
| cut, and z is a number, below | 195 |
| k is far, not cut | 113 |
| k is -far, not cut | 104 |
| k is one beyond far, cut | 91 |
| k is one beyond -far, cut | 93 |
| reason 5 is allowed, E is below the edge | 31 |
| reason 5 is allowed, E is above the edge | 31 |
| reason 5 is allowed at the edge of far + 1 | 20 |
| reason 5 is allowed at the edge of -far | 20 |
| an edge is from 10^-12 to 4 · 10^-12 away, E is below it | 31 |
| an edge is from 10^-12 to 4 · 10^-12 away, E is above it | 31 |
| nearer than 10^-12 to an edge beyond those of the rule | 40 |

Faults: Balance: a month is 1,000,000,001; Scale: b 1,001; Size: one month too many; Least: least 201; Year: from is to + 1; Year: from and to are 10,000; Size: 6 months; Far: far 0; Scale: a 1,001; Size: whole years; Balance: a month is -1,000,000,001, outside the reference; Scale: a 0; Year: first 9,001; Size: no month; Year: first 0; Year: from and to are 0; Size: one month too few; Least: least 3; Year: to 10,000; Year: from 0; Scale: b 0; Far: far is one too large; Size: 201 years; Balance: a month is -1,000,000,001; Far: no far is small enough; Balance: a month is 1,000,000,001, outside the reference.

**Planted faults.** 52 wrong copies of `spei.py` were asked the 2,000 questions of seed 1. All were found. The fewest: floating-point numbers for E and N 2, two names of a refusal exchanged 21, |t| below 10^-6 taken as 0 39, edges moved by 10^-12 53. Copies that ran without end on some questions were stopped after about 60 wrong ones.

**Not tested.** `ValueError`. A distance to an edge far below 10^-12: none was built, and so the digits beyond that are used only by the argument. A program with floating-point numbers is wrong in only 2 questions, so these questions do not show that a program has bounds.
