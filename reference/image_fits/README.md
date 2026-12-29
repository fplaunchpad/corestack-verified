# A plain program for a series filled from another one, a profile over rings, and two columns that should agree

It follows the words of `experiments/coverage/images/rule_6.md` and nothing else: the line by least squares (section 2), a series filled from another one (3), a profile over rings with its score (4) and two columns that should agree (5). It is a test for other programs: it is not verification and proves nothing. All numbers are whole numbers or exact fractions, and none is a floating-point number.

- `image_fits.py`: the rule. `answer(question)` takes any question.
- `examples.py`: the 36 worked examples with their figures. 67 checks, all agree.
- `made_up.py [SEED [COUNT [KIND]]]`: made-up questions, and how often they reach each case. The kinds are `filled`, `profile` and `cells`. It ends with an error when a case is too seldom, or when an answer is not the one it works out itself. 2,000 questions of each kind take about 3 seconds together, `profile` alone 2.
- `made_up.py SEED COUNT KIND --write`: the same questions with their answers as text, in the form below. 2,000 questions of `filled` are 15 MB, as about 125 of them have a list of 10,001 images.

Run in this folder with `../../.tools/venv/bin/python`. Only the standard library is used, and no code of other folders.

**For a comparison.** `made_up.made(kind, seed, count)` gives `(question, cases, answer)`, all from `made_up.py` alone, which does not import `image_fits.py` for it. `made_up.questions(kind, seed, count, answer)` gives `(question, answer(question), cases)` for any function `answer`, and compares nothing. `made_up.large(kind)` gives `(question, answer)` for a few questions with the longest lists: 10,000 images in both lists with 400 dates and bands up to 10^40, 400 pairs with `least` 400, 64 rings of up to 10^15, and 1,000 cells with `least` 1,000. They take about 4 seconds and 260 MB, and both programs agree on them.

The answers of `made_up.py` come another way:

| | `image_fits.py` | `made_up.py` |
|---|---|---|
| line | the sums of section 2 | distances to the two means |
| median | the middle of the numbers in order | the smallest and the largest number with half of the numbers on its side, by counting |
| images of a window | cut out of the list in the order of time | gathered day by day |
| polynomial | the recurrence of the rule | the normal equations in the powers of i |
| score | the slopes added up | the difference of two sums from the first piece on |
| middle slope | each two pairs once | each two pairs from both sides, so each slope twice |

Both programs have one author, so a wrong reading of the words would be in both.

## The form of a question and of an answer

One line of JSON for each question: a list of two objects, the question and its answer. Every number is a whole number without a point or an exponent. **Answers can be beyond 64 bits**, so they have to be read as whole numbers of any length. Missing (`M`) is `null`. Words are in double quotes and are those of the rule. The members of an object are found by their names. Their order says nothing. The order of `rings` and of `dates` does, and that of the images and the pairs changes no answer.

```
[{"question": "filled", "first": 0, "last": 32, "step": 16, "length": 16, "end": "whole", "own": [[0, 3, 1], [2764800000, 2, 2]], "modis": [[0, 6000, 0], [1382400000, 4500, 0], [2764800000, 3000, 1]], "before": 8, "after": 8, "quality": "median", "fit_to": 3, "least": 2, "zero": "none", "a": 1000000, "b": 1}, {"dates": [[500000, 0, 10, 1], [250000, 1, 8, 0], [0, 0, 10, 1]], "pairs": 2, "because": 0, "sign": 1, "square": 1000000}]
[{"question": "profile", "rings": [60, 50, 40, 30, 30, 30, 30, 20, 10], "threshold": 10, "degree": 8, "start": "first", "inner": 100, "apart": 50, "a": 1, "b": 1}, {"distance": 400, "reason": 0, "flag": 1, "score": 10}]
[{"question": "cells", "pairs": [[1, 3], [2, 3], [4, 3]], "cell": 100, "least": 3, "ratio": [10000, 1], "area": [1, 1]}, {"slope": [0, 0], "offset": [3, 0], "square": [null, 3], "middle slope": [0, 0], "middle offset": [3, 0], "error": [1, 0], "percent": [100, 0]}]
[{"question": "cells", "pairs": [], "cell": 0, "least": 3, "ratio": [1, 1], "area": [1, 1]}, {"refused": "Size"}]
```

A question that is refused has the answer `{"refused": NAME}` and nothing else.

| `question` | Members of the question | Members of the answer | NAME |
|---|---|---|---|
| `filled` | `first`, `last`, `step`, `length`: `A`, `B`, `S`, `L`; `end`: `whole` or `cut`; `own`: a list of `[time, p, q]`; `modis`: a list of `[time, value, quality]`; `before`, `after`; `quality`: `median` or `worst`; `fit_to`; `least`; `zero`: `none` or `zero`; `a`, `b` | `dates`: for each date `[value, way, mark, number]`; `pairs`; `because`; `sign`; `square` | `Dates`, `Size`, `Time`, `Value`, `Quality`, `Least`, `Scale` |
| `profile` | `rings`: a list of numbers or `null`; `threshold`; `degree`; `start`: `first`, `third` or `best`; `inner`, `apart`; `a`, `b` | `distance`, `reason`, `flag`, `score` | `Size`, `Value`, `Threshold`, `Degree`, `Rings`, `Scale` |
| `cells` | `pairs`: a list of `[x, y]`; `cell`; `least`; `ratio`, `area`: each `[a, b]` | `slope`, `offset`, `square`, `middle slope`, `middle offset`, `error`, `percent`: each `[figure, reason]` | `Size`, `Value`, `Area`, `Least`, `Scale` |

A time is in milliseconds. p, q, a value and a quality are numbers or `null`. In an answer `value`, `mark`, `sign`, `square`, `distance`, `flag`, `score` and the first five figures can be `null`.

A word that is no choice stops the program with `ValueError`. `made_up.py` asks none.

## Where the words are wrong

No figure of an answer in the examples is wrong, and no step of the rule. These sentences beside the steps were, and have been corrected since:

1. **"For 64 rings it has 19 digits with degree 8 and 22 with degree 12"** (section 4, *How large it gets*). Both figures are right, but they are not the largest. With degree 8 it is 20 digits for 54 rings (35,960,933,102,177,483,400). The largest of all is 24 digits, for 64 rings and degree 11: 217,096,309,992,947,996,772,000. With degree 12 it is 23 for 55 rings. This matters to a program that sets the width of its numbers by this sentence. Better: "Over 4 to 64 rings it has up to 20 digits with degree 8, and up to 24 with any degree (64 rings, degree 11)."
2. **"With two cells the square is always 1"** (section 5, CHOICE, `least`). Smallest case: (0, 0) and (1, 0) with `least` 2 have the square `M` with reason 3, and (0, 0) and (0, 1) have it with reason 2. Better: "With two cells that differ in x and in y the square is always 1."
3. **"Two pairs always fit exactly"** (section 3, CHOICE, `least`). Two pairs with one value of MODIS and two own values have no line, as in example 7. Better: "a line through two pairs with different x always fits exactly."
4. **"Only a score that is so close to the threshold, or to another score, can change an answer"** (section 4, *Rounded rings*). The score is a part of the answer, and it moves with the rings. Smallest kind of case: 3 2 1 0 0 with `degree` 4, `first`, `threshold` 1 and the scale 10 has the score 10, and 4 2 1 0 0 has 13. Better: "The score that is given is off by as much. The distance and the flag change only when a score is so close to the threshold or to another score."

The figure 1.51 in the same paragraph holds, but it is the bound for score(0, 9) (1.503), which no step looks at. For the scores that a step looks at it is 0.60, with 29 rings and degree 8.

## Where the words leave something open

Nothing that changes an answer. Three things are said once, or only by an example, and were read so:

1. **A filled value beyond `fit to`.** `fit to` chooses the pairs of the line. A date whose quality is above it is still filled, with the mark of that quality.
2. **The number of pairs with *because* 1.** It is the number that was found, not 0 (examples 6 and 13). It counts only pairs with a quality of at most `fit to`.
3. **The windows of MODIS** may begin before day 0, and are empty when `before` and `after` are both 0. With `cut` the window of the date `B` is empty.

## What the made-up questions reach

In 2,000 questions of each kind with seed 1 (`made_up.py 1`). Each case occurs at least 20 times: `filled` for the seeds 1 to 10, the other two for the seeds 1 to 30.

"At the end" of a window is its first moment outside. The names with "no flag" have a score that is at least the threshold, with places that are not looked at for the flag.

A copy of `image_fits.py` with one planted mistake was asked the 2,000 questions of seed 1, when bands went up to 10^15. Of 53 mistakes 52 were noticed: ends of windows and of the range of j, each step of the ties, the medians, the marks, and slopes put in order with too few digits. The one that was not, p + q ≤ 0 in place of p + q = 0, changes no answer, as bands below 0 are gone before it. Each check of a range left out was noticed, and so was each exchange of two that follow each other.

For the bands up to 10^40 and the medians around `fit to` 14 more mistakes were planted, and each was noticed: bands only to 10^15 (114 wrong answers in 2,000), each limit moved by one unit (62 to 97), bands as floating-point numbers (140), cut to 64 bits (36) or to 128 (13), and a median quality of 1.5 taken as 1 before it is compared (58), and the larger k or the smaller j of equal scores (47 to 74). A median that is rounded up changes no answer, as `fit to` is whole.

**Not tested.** A word that is no choice. Lists of lengths between those of the random questions (up to about 20 images, 31 pairs, 400 dates) and those of `large`, but for the refused ones of 10,001 images and 1,001 pairs. The sentences of the rule on CoRE Stack, on other calculations and on real data (sections 0 and 7) were not checked, except that a fall from 0.3 to 0.2 over the first six ring steps gives no distance with `third` and 550 m with `first`, as point 6 of section 7 says.

### filled

| Case | Times | Case | Times |
|---|---|---|---|
| `A` is 0 | 230 | a band is one beyond 10^15 | 41 |
| `A` is 84,005 | 40 | a value from two bands between 10^15 and 10^40 | 79 |
| `B` is 0 | 44 | p + q = 0, with two zeros, `none` | 44 |
| `B` is 84,005 | 47 | p + q = 0, with two zeros, `zero` | 36 |
| `S` is 1 | 77 | p + q = 0, with one below 0, `none` | 65 |
| `S` is 366 | 47 | p + q = 0, with one below 0, `zero` | 51 |
| `L` is 1 | 55 | a value of MODIS is -1,000,000,000 | 76 |
| `L` is 366 | 42 | a value of MODIS is 1,000,000,000 | 74 |
| `before` is 0 | 47 | a quality is missing | 193 |
| `before` is 366 | 39 | a quality is 0 | 655 |
| `after` is 0 | 43 | a quality is 1 | 627 |
| `after` is 366 | 39 | a quality is 2 | 467 |
| `fit to` is 0 | 57 | a quality is 3 | 509 |
| `fit to` is 3 | 369 | MODIS: a quality without a value | 178 |
| `least` is 2 | 464 | MODIS: a value without a quality | 165 |
| `least` is 400 | 30 | the window is cut | 206 |
| a is 1 | 190 | an own image is lost by `cut` | 107 |
| a is 1,000,000,000 | 45 | the window is cut to nothing | 171 |
| b is 1 | 603 | all own images of a window are without a value | 93 |
| b is 1,000,000,000 | 51 | some own images of a window are without a value | 146 |
| `end` is `whole` | 609 | MODIS: values and no quality in a window | 79 |
| `end` is `cut` | 215 | MODIS: qualities and no value in a window | 52 |
| `quality` is `median` | 569 | the median of the qualities is 0 and a half | 174 |
| `quality` is `worst` | 255 | the median of the qualities is 1 and a half | 280 |
| `zero` is `none` | 397 | the median of the qualities is 2 and a half | 147 |
| `zero` is `zero` | 427 | the worst quality is not the median, `median` | 416 |
| `fit to` is 1 | 229 | the worst quality is not the median, `worst` | 159 |
| `fit to` is 2 | 169 | a pair with the median quality 1 and a half, `fit to` is 1 | 48 |
| the number of dates is 1 | 123 | a pair with the median quality 1 and a half, `fit to` is 2 | 42 |
| the number of dates is 400 | 32 | a pair at the limit `fit to` | 244 |
| `B` is a date | 721 | a pair half a quality above `fit to` | 58 |
| `B` is no date | 103 | a pair beyond `fit to` | 187 |
| own: no image | 87 | a pair below `fit to` | 489 |
| own: two images with one time | 167 | way 0 | 671 |
| own: not in the order of time | 509 | way 1 | 276 |
| own: a time is 0 | 76 | way 2 | 166 |
| own: a time is 10,000,000,000,000 | 45 | way 3 | 349 |
| own: an image at the first moment of a window | 256 | an own value: a half above 0 goes up | 128 |
| own: an image at the last moment of a window | 177 | an own value: a half below 0 goes up | 122 |
| own: an image at the end of a window | 215 | a filled value: a half above 0 goes up | 44 |
| own: an image just before the start of a window | 154 | a filled value: a half below 0 goes up | 41 |
| own: a median of 1 | 560 | own, without a value of MODIS | 121 |
| own: a median of 2 | 135 | own, with a value of MODIS | 628 |
| own: a median of 3 | 80 | an own value is 0 | 125 |
| own: a median of 4 or more | 59 | filled, with the mark 8 by 0 | 162 |
| own: the two in the middle are equal | 40 | filled, with the mark 10 by 0 and a half | 53 |
| own: the two in the middle differ | 146 | filled, with the mark 5 by 1 | 61 |
| own: equal numbers in a median | 85 | filled, with the mark 10 by 1 and a half | 68 |
| MODIS: no image | 71 | filled, with the mark 2 by 2 | 39 |
| MODIS: two images with one time | 166 | filled, with the mark 2 by 2 and a half | 50 |
| MODIS: not in the order of time | 675 | filled, with the mark 2 by 3 | 59 |
| MODIS: a time is 0 | 160 | a filled value is above 1 | 42 |
| MODIS: a time is 10,000,000,000,000 | 52 | a filled value is below -1 | 36 |
| MODIS: an image at the first moment of a window | 209 | filled, and no quality is there | 22 |
| MODIS: an image at the last moment of a window | 180 | way 2, and no line | 134 |
| MODIS: an image at the end of a window | 199 | way 2, and a line | 32 |
| MODIS: an image just before the start of a window | 135 | an own image is in two windows | 43 |
| MODIS: a median of 1 | 557 | an own image is in no window | 195 |
| MODIS: a median of 2 | 539 | *because* is 0 | 295 |
| MODIS: a median of 3 | 96 | *because* is 1 | 497 |
| MODIS: a median of 4 or more | 102 | *because* is 2 | 32 |
| MODIS: the two in the middle are equal | 436 | 0 pairs | 249 |
| MODIS: the two in the middle differ | 202 | 1 pairs | 175 |
| MODIS: equal numbers in a median | 523 | 2 pairs | 126 |
| both lists are empty | 44 | as many pairs as `least` | 98 |
| p is missing | 71 | one pair less than `least` | 131 |
| p is below 0 | 113 | *because* 1, and all x equal | 30 |
| p alone is 0 | 91 | `fit to` takes the line away | 82 |
| p is -10,000,000,000,000,000,000,000,000,000,000,000,000,000 | 45 | the sign is -1 | 105 |
| p is 10,000,000,000,000,000,000,000,000,000,000,000,000,000 | 70 | the sign is 0 | 76 |
| p is between 10^15 and 10^40 in size | 88 | the sign is 1 | 114 |
| q is missing | 82 | the square is missing with a line | 41 |
| q is below 0 | 103 | the square is 0 | 35 |
| q alone is 0 | 95 | the square is a million | 76 |
| q is -10,000,000,000,000,000,000,000,000,000,000,000,000,000 | 46 | the square is in between | 143 |
| q is 10,000,000,000,000,000,000,000,000,000,000,000,000,000 | 77 | the square: a half above 0 goes up | 61 |
| q is between 10^15 and 10^40 in size | 88 | a pair comes twice | 60 |

Refused, 21 times each: *Dates*: `A` -1; `A` 84,006; `B` 84,006; `B` is `A` - 1; `step` 0; `step` 367; `length` 0; `length` 367; `before` -1; `before` 367; `after` -1; `after` 367. *Size*: 401 dates; 10,001 own images and none of MODIS; 10,001 images of MODIS and no own. *Time*: own: -1; own: 10,000,000,000,001; modis: -1; modis: 10,000,000,000,001. *Value*: p -10,000,000,000,000,000,000,000,000,000,000,000,000,001; p 10,000,000,000,000,000,000,000,000,000,000,000,000,001; q -10,000,000,000,000,000,000,000,000,000,000,000,000,001; q 10,000,000,000,000,000,000,000,000,000,000,000,000,001; MODIS -1,000,000,001; MODIS 1,000,000,001. *Quality*: a quality -1; a quality 4; fit_to -1; fit_to 4. *Least*: least 1; least 401. *Scale*: a 0; a 1,000,000,001; b 0; b 1,000,000,001.

Two at once, 21 times each: all 21 pairs of two names.

Refused beside other arguments: `S` is out of its range, and there is one date 22; own: a time out of range, and nothing else is there 22; modis: a time out of range, and nothing else is there 22; a band out of range beside a missing part 40; a band out of range outside all windows 44; a value of MODIS out of range beside a missing part 20; a value of MODIS out of range outside all windows 22; a quality out of range beside a missing part 20; a quality out of range outside all windows 22; Dates, and `end` is `whole` 198; Dates, and `end` is `cut` 180; Dates, and `quality` is `median` 198; Dates, and `quality` is `worst` 180; Dates, and `zero` is `none` 189; Dates, and `zero` is `zero` 189; Dates, and no own image 200; Dates, and no image of MODIS 183; Size, and `end` is `whole` 88; Size, and `end` is `cut` 80; Size, and `quality` is `median` 88; Size, and `quality` is `worst` 80; Size, and `zero` is `none` 84; Size, and `zero` is `zero` 84; Size, and no own image 71; Size, and no image of MODIS 73; Time, and `end` is `whole` 88; Time, and `end` is `cut` 80; Time, and `quality` is `median` 88; Time, and `quality` is `worst` 80; Time, and `zero` is `none` 84; Time, and `zero` is `zero` 84; Time, and no own image 56; Time, and no image of MODIS 35; Value, and `end` is `whole` 99; Value, and `end` is `cut` 90; Value, and `quality` is `median` 99; Value, and `quality` is `worst` 90; Value, and `zero` is `none` 95; Value, and `zero` is `zero` 94; Value, and no own image 38; Value, and no image of MODIS 71; Quality, and `end` is `whole` 66; Quality, and `end` is `cut` 60; Quality, and `quality` is `median` 66; Quality, and `quality` is `worst` 60; Quality, and `zero` is `none` 63; Quality, and `zero` is `zero` 63; Quality, and no own image 71; Quality, and no image of MODIS 38; Least, and `end` is `whole` 33; Least, and `end` is `cut` 30; Least, and `quality` is `median` 33; Least, and `quality` is `worst` 30; Least, and `zero` is `none` 31; Least, and `zero` is `zero` 32; Least, and no own image 35; Least, and no image of MODIS 34; Scale, and `end` is `whole` 44; Scale, and `end` is `cut` 40; Scale, and `quality` is `median` 44; Scale, and `quality` is `worst` 40; Scale, and `zero` is `none` 42; Scale, and `zero` is `zero` 42; Scale, and no own image 50; Scale, and no image of MODIS 42.

### profile

| Case | Times | Case | Times |
|---|---|---|---|
| `start` is `first` | 343 | pieces: 3 | 215 |
| `start` is `third` | 340 | pieces: 4 | 308 |
| `start` is `best` | 645 | pieces: 5 | 114 |
| threshold is 1 | 237 | pieces: 6 or more | 367 |
| threshold is 1,000,000,000,000,000 | 55 | a flag of 0 with a distance | 154 |
| degree is 0 | 77 | a flag of 0 without a distance | 411 |
| degree is 12 | 601 | a flag of 1 with a distance | 346 |
| inner is 0 | 158 | a flag of 1 without a distance | 296 |
| inner is 1,000,000 | 177 | a score that is looked at is the threshold | 239 |
| apart is 1 | 173 | a score that is looked at is just below the threshold | 267 |
| apart is 1,000,000 | 153 | the flag comes from a score at the threshold | 287 |
| a is 1 | 752 | the flag comes from k = 0 alone | 279 |
| a is 1,000,000,000 | 91 | the flag comes from k = 1 alone | 40 |
| b is 1 | 601 | the flag comes from k = 2 alone | 108 |
| b is 1,000,000,000 | 73 | the flag comes from j = k + 2 alone | 176 |
| the number of rings is 4 | 64 | the flag comes from j = k + 3 alone | 70 |
| the number of rings is 64 | 121 | the flag comes from j = k + 4 alone | 49 |
| the last piece has 2 places | 487 | the flag comes from j = k + 5 alone | 112 |
| the last piece has 3 places | 296 | the flag comes from the last piece alone | 341 |
| the last piece has 4 places | 545 | no flag, with a score that is reached by j below k + 2 | 242 |
| degree below n - 1 | 664 | no flag, with a score that is reached by j above k + 5 | 57 |
| degree at n - 1 | 152 | no score is looked at | 152 |
| degree above n - 1 | 512 | the last piece has the highest score | 524 |
| a ring is -1,000,000,000,000,000 | 113 | `first` and `third` give two distances | 390 |
| a ring is 1,000,000,000,000,000 | 110 | `first` and `best` give two distances | 58 |
| reason 0 | 500 | `third` and `best` give two distances | 384 |
| reason 1 | 121 | the score: a half above 0 goes up | 21 |
| reason 2 | 707 | `best` takes k = 0 | 253 |
| missing: every ring | 24 | `best` takes k = 1 | 43 |
| missing: several rings | 24 | `best` takes k = 2 | 33 |
| missing: the first ring | 25 | of equal scores, the larger j is taken | 47 |
| missing: the last ring | 24 | of equal scores, the smaller k is taken | 31 |
| missing: a ring in the middle | 24 | of equal scores, the smaller k is taken, and another has a larger j | 74 |
| pieces: 1 | 50 | a lower score is reached too | 286 |
| pieces: 2 | 153 | another degree gives another answer | 217 |

Refused, 21 times each: *Size*: no ring; 3 rings; 65 rings. *Value*: a ring -1,000,000,000,000,001; a ring 1,000,000,000,000,001. *Threshold*: threshold 0; threshold 1,000,000,000,000,001. *Degree*: degree -1; degree 13. *Rings*: inner -1; inner 1,000,001; apart 0; apart 1,000,001. *Scale*: a 0; a 1,000,000,001; b 0; b 1,000,000,001.

Two at once, 21 times each: all 15 pairs of two names.

Refused beside other arguments: a ring out of range beside a missing one 28; Size, and `start` is `first` 56; Size, and `start` is `third` 56; Size, and `start` is `best` 56; Size, and a ring is missing 86; Value, and `start` is `first` 42; Value, and `start` is `third` 42; Value, and `start` is `best` 42; Value, and a ring is missing 87; Threshold, and `start` is `first` 35; Threshold, and `start` is `third` 35; Threshold, and `start` is `best` 35; Threshold, and a ring is missing 72; Degree, and `start` is `first` 28; Degree, and `start` is `third` 28; Degree, and `start` is `best` 28; Degree, and a ring is missing 56; Rings, and `start` is `first` 35; Rings, and `start` is `third` 35; Rings, and `start` is `best` 35; Rings, and a ring is missing 74; Scale, and `start` is `first` 28; Scale, and `start` is `third` 28; Scale, and `start` is `best` 28; Scale, and a ring is missing 59.

### cells

| Case | Times | Case | Times |
|---|---|---|---|
| 1 pairs | 72 | the offset: a half above 0 goes up | 50 |
| 2 pairs | 167 | the offset: a half below 0 goes up | 46 |
| 3 pairs | 308 | the middle slope: a half above 0 goes up | 68 |
| 4 pairs or more | 865 | the middle slope: a half below 0 goes up | 66 |
| `cell` is 1 | 168 | the middle offset: a half above 0 goes up | 96 |
| `cell` is 1,000,000,000,000,000,000 | 148 | the middle offset: a half below 0 goes up | 53 |
| `least` is 2 | 468 | the square: a half above 0 goes up | 151 |
| `least` is 1,000 | 55 | the error: a half above 0 goes up | 238 |
| a of `ratio` is 1 | 812 | the percent: a half above 0 goes up | 191 |
| a of `ratio` is 1,000,000,000 | 86 | the slope is below 0 | 337 |
| b of `ratio` is 1 | 842 | the slope is 0 | 120 |
| b of `ratio` is 1,000,000,000 | 83 | the slope is above 0 | 573 |
| a of `area` is 1 | 899 | the offset is below 0 | 241 |
| a of `area` is 1,000,000,000 | 119 | the offset is 0 | 70 |
| b of `area` is 1 | 890 | the offset is above 0 | 719 |
| b of `area` is 1,000,000,000 | 78 | the middle slope is below 0 | 285 |
| x is -1,000,000,000,000,000 | 140 | the middle slope is 0 | 200 |
| x is 1,000,000,000,000,000 | 138 | the middle slope is above 0 | 545 |
| y is -1,000,000,000,000,000 | 39 | the middle offset is below 0 | 221 |
| y is 1,000,000,000,000,000 | 92 | the middle offset is 0 | 167 |
| x - y is below 0 | 1070 | the middle offset is above 0 | 642 |
| x - y is 0 | 630 | the error is 0 | 170 |
| x - y is above 0 | 1083 | the rounded error gives another percent | 217 |
| as many pairs as `least` | 402 | two pairs with one x, and a line | 720 |
| one pair less than `least` | 207 | two pairs with one y, and a line | 713 |
| reason 0 | 1030 | one slope | 81 |
| reason 1 | 307 | an even number of slopes | 347 |
| reason 2 | 75 | an odd number of slopes | 602 |
| reason 3 | 79 | the two slopes in the middle differ | 157 |
| reason 1, and all x equal | 48 | equal slopes | 677 |
| reason 1, and all y equal | 48 | two slopes that differ by less than 2^-60 | 57 |
| reason 2, and all y equal | 35 | the square is 0 | 41 |
| a pair comes twice | 563 | the square is 1 | 194 |
| the median of an even number of errors | 690 | the square is in between | 716 |
| the median of an odd number of errors | 722 | the median of y - slope · x is another middle offset | 426 |
| the slope: a half above 0 goes up | 40 | the rounded middle slope gives another middle offset | 380 |
| the slope: a half below 0 goes up | 62 |  |  |

Refused, 21 times each: *Size*: no pair; 1,001 pairs. *Value*: x -1,000,000,000,000,001; x 1,000,000,000,000,001; y -1,000,000,000,000,001; y 1,000,000,000,000,001. *Area*: cell 0; cell 1,000,000,000,000,000,001. *Least*: least 1; least 1,001. *Scale*: a of `ratio` 0; a of `ratio` 1,000,000,001; b of `ratio` 0; b of `ratio` 1,000,000,001; a of `area` 0; a of `area` 1,000,000,001; b of `area` 0; b of `area` 1,000,000,001.

Two at once, 21 times each: all 10 pairs of two names.

Refused beside other arguments: Value, and fewer pairs than `least` 65; Value, and all x equal 26; Area, and fewer pairs than `least` 37; Area, and all x equal 30; Least, and fewer pairs than `least` 32; Least, and all x equal 22; Scale, and fewer pairs than `least` 73; Scale, and all x equal 62.
