# A plain program for whole chains from the images to the figure

It follows the words of `experiments/coverage/images/rule_9.md`, sections 1 to 6, and of the sections it names in rules 1, 3, 5 and 8, and nothing else. It is a test for other programs: it is not verification and proves nothing. Only the standard library of Python is used.
Run in this folder with `../../.tools/venv/bin/python`.

- `image_chains.py`: the rule. `answer(question)` takes any question.
- `examples.py`: the worked examples 1 to 13 and 17 to 19, the refusals with two faults, and a few more. 29 checks, all agree.
- `made_up.py [SEED [COUNT [KIND]]]`: made-up questions of seven kinds, 2,000 of each, about 15 seconds in all: `class maps`, `means`, `figures`, `kernel` and `cells`, and with one fault each `refused images` (`means` and `figures`) and `refused days` (`cells` and `class maps`). It ends with an error when a case is too seldom, or when an answer is not the one it works out itself. `--cases` prints how many questions each case has.
- `made_up.py SEED COUNT KIND --write`: the questions with their answers as text, in the form below.

**For a comparison.** `made_up.made(seed, count, kind)` gives `(question, cases, answer)`, all from `made_up.py` alone. `made_up.questions(seed, count, answer, kind)` gives `(question, answer(question), cases)` for any function `answer`, and compares nothing. `made_up.undecided(seed)` gives 40 questions with `kernel` that lie within 10^-30 of a half. In ten of them one index is 0 and the other far from 0, as (3, 3) and (11, -9) with `below` = `use`: v is just below 1/2, so this needs no strange numbers. The rule allows `M` with reason 5 there, and the answer of the list too. In all other questions reason 5 is a fault: they are at least 10^-29 away from a half.

## The form of a question and of an answer

One line of JSON for each question: a list of the question and its answer. Every number is a whole number without a point or an exponent. Missing (`M`) and `none` for `limits` are `null`. The members of an object are found by their names.

```
[{"question": "figures", "windows": {"way": "one", "from": 0, "to": 1}, "zone": 0, "sensors": [{"masks": [16], "p": [["back", 114061, -1630, 100000]], "q": [], "limits": [0, 1, 1]}], "images": [[0, 1, [64], [10066330, 25], 3]], "below": "none", "zero": "zero", "what": "median", "a": 1000000, "b": 1}, {"windows": [[null, 2, 1, 0]]}]
```

- `question`: `class maps` (section 3), `means` (section 4), `figures` (section 5) or `cells` (section 6).
- `windows`: `{"way": "one", "from", "to"}`, `{"way": "months", "y", "m", "n"}`, `{"way": "year", "y"}` or `{"way": "steps", "A", "B", "S", "L", "end"}` with `end` `cut`, `whole` or `fit`.
- `sensors`: `masks`; `p` and `q`, the lines of each band, each `[way, m, c, d]`; `limits`: `null` or `[lo, hi, under]`.
- `images` of `means` and `figures`: `[time, sensor, quality numbers, p, q]`. The sensor counts from 1. p and q are a whole number, a decimal `[N, e]`, or missing: `null`, or `[null, e]`, whose e has to be in its range too.
- `below`: `none` or `use`. `zero`: `none` or `zero`. `what` of `figures`: `median`, `mean` or `kernel`.
- `cells`: `windows`, no `zone`, `place` `[right, up]`, `images` `[first day, span, [lower left, lower right, upper left, upper right]]`, `lo`, `hi`, `short` (`none` or `leave`), `by` (`start` or `days`), `what` (`total` or `mean`), `least`, `a`, `b`.
- `class maps`: `weights`; `groups`, each `"all"` or a list of classes; `maps` `[year, classes]`; `A`; `length`; `images` `[day, values]`; `lo`, `hi`, `least`, `a`, `b`, and `a2`, `b2` for a' and b'.
- The answer of the first three kinds is `{"windows": [...]}`, one entry for each window in the order of the list: `[figure, reason, n, k]` for `figures`, `[figure, reason, n, n_p, n_q]` for `means`, `[figure, reason, n, C]` for `cells`. With `fit` the list can be empty.
- The answer of `class maps` is `{"n", "W", "maps", "images"}`. A map is `[open, [[m, S, share, S'] for each group]]`. An image is `[year of its map, [[mean, reason, k, K, known share] for each group]]`.
- A question that is refused has the answer `{"refused": NAME}` and nothing else.

## Two ways

| | `image_chains.py` | `made_up.py` |
|---|---|---|
| fractions | `Fraction` | two whole numbers, never brought to lowest terms |
| the calendar | counted from the lengths of the months | `datetime` |
| an image in a window | milliseconds at both ends | the local day of the image |
| bits | `&` | sets of the numbers of the bits |
| the median | in order | for each number, how many are smaller and how many are equal |
| tanh | a series between two whole numbers | `exp` of `decimal`, with more digits until the distance to a half is clear |
| the window of a date | from the first on | a division |
| the groups of pixels | pixel by pixel | a table of sums for each class |
| four cells | the sum with four weights | along x and then along y; with a missing cell the parts of the area opposite to each |
| days of a span | the smaller end less the larger beginning | day by day |

Both programs have one author, so a wrong reading of the words would be in both.

## The words

What could be read in two ways, and how it is read here:

- **The bound for a wrong place in section 6** (7 · 10^-5 for one billionth) holds only when all four cells are there. With `leave` and the lower left cell missing, lower right 0 and upper left 32,700, the place (0, 1) gives 32,700 and (1, 1) gives 16,350. The program has no use for the bound.
- **`up` at the rounding.** "1 less the rest of L, both in billionths and nearest": 1 is taken off before the rounding. The other order differs by one billionth where the rest is a half of one. This is work of the caller.
- **`C` maps in section 3.** Rule 3 allows 1,000, but the years are all different and from 1970 to 2199. So 231 to 1,000 maps are always *Date*, and 1,001 are *Size*.
- **All four ways of windows in section 6.** Section 5 of rule 1 has one window. Here it is a list, as section 6 says.
- **The answer does not repeat the windows**, as `figures from images` in rule 1, section 6b, does.
- **A missing quality number with the mask 0** makes the image not clear: "no quality number is `M`" comes first.
- **An empty list with `fit`** gives an empty answer and is no refusal, as in rule 1.
- **A list of quality numbers of the wrong length** is no question, unless something before it is refused. The made-up questions have it only in an image that names no sensor, which is *Sensor*.
- **`least` in section 6** is looked at with `start` too when it is out of its range, and is not used then.

## What the made-up questions reach

A case of a question is a *slip*: a fault that changes its answer. `made_up.py` works out each answer by the rule and then once with each slip, so a question counts only when the slip shows. Every slip is found by at least 20 of the 2,000 questions of its kind, for the seeds 1 to 10. Some with seed 1:

| The hand-over | Slip | Questions |
|---|---|---|
| a rounded number | a band in millionths: `means`, `figures`, `kernel` | 72, 262, 172 |
| | the two means in millionths, or in whole numbers | 83, 375 |
| | an index in millionths, or in the unit of the answer: `figures` | 301, 109 |
| | the same: `kernel` | 510, 403 |
| | the square, or each tanh, rounded: `kernel` | 523, 184 |
| | the value between the four cells in whole numbers, or in thousandths | 201, 28 |
| | numbers of 64 bits: `means`, `figures`, `kernel` | 37, 142, 38 |
| p for q | p and q exchanged: `means`, `figures` | 714, 816 |
| | the lines of p for both, of q for both, exchanged: `figures` | 431, 318, 431 |
| | the lines, or the masks, of the next sensor: `figures` | 410, 157 |
| the map of another year | that of the year before, the year after, the date itself, the end of the window | 1,051, 1,063, 853, 1,071 |
| | the last day of a window in the next | 562 |
| an image that is not clear | it is taken: `means`, `figures`, `kernel` | 272, 271, 486 |
| | only p, or only q, goes: `means` | 263, 261 |
| | a missing quality number is clear: `figures` | 170 |
| a missing band | it takes the other with it, or is 0: `means` | 158, 84 |
| | the mean of the indices for the index of the means | 605 |
| the median of close numbers | put in order by numbers of 64 bits: `figures` | 71 |
| | the lower, or the upper, of the two in the middle: `kernel` | 401, 402 |
| | the middle of the indices and then the square: `kernel` | 227 |
| the four cells | `right` and `up` exchanged | 533 |
| | the mean first and then the line | 407 |
| | `valid` after the line | 342 |
| | a missing cell with the weight 0 counts | 46 |

`p and q exchanged` is no slip of `kernel`: D and -D have one square, so only an image with `below` or with other lines could show it. An index needs both bands, so a slip that takes away only p or only q is one of `means` alone.

**Refusals.** Each kind of fault stands alone in at least 20 questions of `refused images` or `refused days`. In the other kinds each kind of fault stands beside each kind of the next name at least once, and each two names at least 21 times. Some two cannot stand in one question: two faults of different ways of windows, December 2199 with no month, and 1,001 steps with S 0, S 367 or B before A.

**Ends of the ranges.** At least 20 questions of each kind have numbers at the ends of their ranges, which are taken: ±10^16, e 149, 1,000 windows, 8 sensors, day 84,005, 300 groups, `lo` = `hi`.

## Planted faults

106 faults were put into `image_chains.py` itself, one at a time: 52 with a range left out, 22 with neighbouring refusals exchanged, and 32 in the steps. Each is found by at least 20 questions of one kind with seed 1. The script is not kept.

For the questions with two faults it was looked at whether the second is really there: without the check of the first name the program gives the second name. In 3,543 questions this failed 64 times, and in each of these the second name cannot be worked out without the first: a step of 0 days, an image whose sensor does not exist, a wrong `length`.

## Not tested

More than 6 pixels, 10,000 images at once that are taken, and 1,000 class maps. The refusals of more than 10,000,000 pixels, and of too many pixels times images or maps, are in the program but in no question.
