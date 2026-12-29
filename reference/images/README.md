# A plain program for one pixel over the dates of its images

It follows the words of `experiments/coverage/images/rule_1.md` (windows, a figure of a window, the most frequent class, a month, the value of one image) and `rule_2.md` (the gaps in a series), and nothing else. It is a test for other programs: it is not verification and proves nothing. All numbers are whole numbers or fractions.

- `images.py`: the rule. `answer(question)` takes any question.
- `examples.py`: the worked examples of both files with all their figures, and a few facts beside them, such as the calendar against that of Python. 165 checks, all agree.
- `made_up.py [SEED [COUNT [KIND]]]`: made-up questions, and how often they reach each case. It ends with an error when a case is too seldom, or when the answer to a built-in fault is another refusal. 2,000 questions of each of the ten kinds take about 3 seconds.
- `made_up.py SEED COUNT KIND --write`: the same questions with their answers as text, in the form below.

Run in this folder with `../../.tools/venv/bin/python`. Only the standard library is used, and no code of other folders.

## The form of a question and of an answer

One line of JSON for each question: a list of two objects, the question and its answer. Every number is a whole number without a point or an exponent. Missing (`M`) is `null`. Words are in double quotes and are those of the rule. The members of an object are found by their names. Their order says nothing.

```
[{"question": "valid", "v": 5, "lo": 0, "hi": 9}, {"value": 5}]
[{"question": "valid", "v": 5, "lo": 9, "hi": 0}, {"refused": "Value"}]
[{"question": "month", "way": ["months", 2023, 10], "images": [[19654, null, 8]], "by": "start", "what": "total", "least": 366, "a": 1, "b": 1}, {"value": null, "reason": 2, "n": 0, "days": 0}]
[{"question": "gaps", "days": [0, 1, 4], "values": [0, null, 2], "marks": null, "least": null, "method": "line", "before": null, "after": null, "reach": 120, "single": "copy", "a": 1, "b": 1}, {"dates": [[0, 0, 0], [1, 1, 4], [2, 0, 0]]}]
```

A question that is refused has the answer `{"refused": NAME}` and nothing else, with NAME one of `Window`, `Zone`, `Size`, `Time`, `Value`, `Percent`, `Class`, `Image`, `Date`, `Mark`, `Reach`, `Least`, `Scale`. Else the answer has the members of this table.

| `question` | Members of the question | Members of the answer |
|---|---|---|
| `windows` | `way`: `["one", from, to]`, `["months", y, m, n]`, `["year", y]` or `["steps", A, B, S, L, end]` with `end` `cut`, `whole` or `fit`; `zone` | `windows`: a list of `[from, to]`, in the order of time, which can be empty |
| `images of a window` | `times`: a list of times; `start`, `end`: `from` and `to` of the window; `zone` | `times`: those in the window, from early to late, equal ones as often as they were given |
| `figure` | `values`: a list of values or `null`; `what`: `sum`, `count`, `mean`, `largest` or `percentile`; `p`; `limit2`: a number or `"no limit"`; `no_image`, `no_value`, `none_kept`: `none` or `zero`; `a`, `b` | `value`, `reason`, `images`, `known`, `kept` |
| `figure above another` | as `figure`, but in the place of `limit2` it has `other`: `[value, reason]` of the other answer | as `figure`; the three counts are `null` when `other` is missing |
| `class` | `images`: a list of `[time, class]`, the class or `null`; `start`, `end`, `zone`; `tie`: `low`, `late` or `none` | `class`, `reason`, `votes`, `known`, `leaders` |
| `month` | `way`: `["one", from, to]` or `["months", y, m]`, one month; `images`: a list of `[d, v, s]`, first day, value or `null`, span; `by`: `start` or `days`; `what`: `total` or `mean`; `least`; `a`, `b` | `value`, `reason`, `n`, `days` (the C of the rule) |
| `difference` | `p`, `q`: a number or `null`; `both`: `none` or `zero` | `value` |
| `speed` | `u`, `v`: a number or `null` | `value` |
| `valid` | `v`: a number or `null`; `lo`, `hi` | `value` |
| `gaps` | `days`; `values`, as many, with `null`; `marks`: as many, or `null` for none; `least`: `null` without marks; `method`: `mean` or `line`; `before`, `after`, `reach`; `single`: `copy` or `none`; `a`, `b` | `dates`: for each date `[value, way or reason, number]` |

Three members can hold something that must not be looked at, and the made-up questions make use of it: `p` when `what` is not `percentile`, `reach` when `method` is `mean`, and `before` and `after` when it is `line`. They are then `null`, a number in the range or one outside it. `single` is `null` for `mean`.

With 2,000 questions the text of `class` has about 210 MB and that of `images of a window` about 160 MB, as they have lists of 100,000 and 100,001. The others have less than 10 MB each.

A question that is none of the rule stops the program with `ValueError`: a word that is no choice, lists of different length, a `limit2` that is `null`, an argument that is needed and not given, or an `other` that is missing without a reason from 1 to 3. `made_up.py` asks none.

## Where the words leave something open

I found no contradiction and no wrong example. Four small things are not said. None changes a figure.

1. **The images of a window** (rule 1, section 2). The answer is "the images in it", without an order, and an image also has a value, for which this question names no range. Read: an image is given by its time alone, and the answer has the times from early to late.
2. **A month as `months` with n = 1** (section 5). What another n would be is not said: *Size*, or no question. Read: n is not given.
3. **A figure above another that is missing with the reason 0** (section 3). No answer is like this. Read: no question of the rule.
4. **The number in the place of `limit2`** (section 3). "The refusals are the same". Read: a number outside -2 · 10^9 to 2 · 10^9 is refused with *Value*. The sum of another question can be as large as that.

## What the made-up questions reach

In 2,000 questions of each kind with seed 1 (`made_up.py 1`). Each case occurs at least 20 times for the seeds 1 to 5. For the seeds 6 to 10 four of them have one or two cases that occur 18 or 19 times. The made-up questions run every line of `images.py` but those for `ValueError`.

### windows

| Case | Times | Case | Times |
|---|---|---|---|
| `one` | 136 | `cut`, a step lands on B | 59 |
| `months` | 244 | `cut`, a step lands on the day before B | 31 |
| `year` | 127 | `cut`, a step lands before that | 127 |
| `steps` | 842 | `cut`, the next step is the day after B | 47 |
| zone is -720 | 176 | `cut`, A is B | 22 |
| zone is 840 | 172 | `cut`, the last window would end before B | 42 |
| from is 0 | 43 | `cut`, the last window would end on B | 44 |
| from is 84,005 | 46 | `cut`, the last window would end after B | 131 |
| to is 84,005 | 73 | `cut`, the last window would end the day after B | 24 |
| from is to | 74 | `whole`, one window begins | 63 |
| from is before to | 62 | `whole`, some windows begin | 103 |
| y of a year is 1,970 | 29 | `whole`, 1,000 windows begin | 40 |
| y of a year is 2,198 | 30 | `whole`, a step lands on B | 95 |
| a year of 365 days | 82 | `whole`, a step lands on the day before B | 25 |
| a year of 366 days | 45 | `whole`, a step lands before that | 86 |
| y of months is 1,970 | 64 | `whole`, the next step is the day after B | 39 |
| y of months is 2,199 | 33 | `whole`, A is B | 33 |
| m is 1 | 55 | `whole`, the last window would end before B | 21 |
| m is 12 | 64 | `whole`, the last window would end on B | 25 |
| n is 1 | 55 | `whole`, the last window would end after B | 160 |
| n is 1,000 | 38 | `whole`, the last window would end the day after B | 28 |
| months go into the next year | 143 | `fit`, one window begins | 121 |
| the last month is November 2199 | 49 | `fit`, some windows begin | 233 |
| a February of 29 days | 109 | `fit`, 1,000 windows begin | 65 |
| a February of 28 days | 159 | `fit`, a step lands on B | 127 |
| February 2100 is among the months | 27 | `fit`, a step lands on the day before B | 54 |
| S is 1 | 97 | `fit`, a step lands before that | 238 |
| S is 366 | 98 | `fit`, the next step is the day after B | 112 |
| L is 1 | 73 | `fit`, A is B | 43 |
| L is 366 | 83 | `fit`, the last window would end before B | 70 |
| A is 0 | 255 | `fit`, the last window would end on B | 70 |
| B is 84,005 | 96 | `fit`, the last window would end after B | 279 |
| S below L | 313 | `fit`, the last window would end the day after B | 60 |
| S is L | 82 | `fit` leaves out a window that would end after day 84,005 | 41 |
| S above L | 447 | `fit` leaves out none | 140 |
| `cut`, one window begins | 74 | `fit` leaves out some | 149 |
| `cut`, some windows begin | 99 | `fit` leaves out all | 130 |
| `cut`, 1,000 windows begin | 44 | `whole` ends on day 84,005 | 57 |

Refused, 21 times each: *Window*: from is -1, to is 84,006, from and to are 84,006, to is the day before from, A is -1, B is 84,006, B is the day before A, S is 0, S is 367, L is 0, L is 367, `whole` ends on day 84,006, m is 0, m is 13, y of months is 1969, y of months is 2200, y of a year is 1969, y of a year is 2200, the month of December 2199, the last of several months is December 2199, the year 2199; *Zone*: zone -721, zone 841; *Size*: n is 0, n is 1,001, 1,001 windows, `cut`, 1,001 windows, `whole`, 1,001 windows, `fit`.
Two at once, 21 times each: Window before Zone, Window before Size, Zone before Size.

### images of a window

| Case | Times | Case | Times |
|---|---|---|---|
| zone is -720 | 198 | an image just before the end | 387 |
| zone is 840 | 219 | an image at the end | 396 |
| zone below 0 | 448 | an image at the moment of an empty window | 205 |
| zone is 0 | 366 | two images at the same time | 636 |
| zone above 0 | 871 | two images on one day at different times | 672 |
| from is 0 | 572 | no image at all | 329 |
| from is 84,005 | 202 | an image at time 0 | 516 |
| to is 0 | 77 | an image at time 10^13 | 492 |
| to is 84,005 | 371 | 100,000 images | 34 |
| from is to | 412 | all images are in | 172 |
| from is before to | 1273 | some images are in | 604 |
| an image just before the first moment | 255 | no image is in | 909 |
| an image at the first moment | 300 |  |  |

Refused, 21 times each: *Window*: from is -1, to is 84,006, from and to are 84,006, to is the day before from; *Zone*: zone -721, zone 841; *Size*: 100,001 images; *Time*: a time -1, a time 10^13 + 1.
Two at once, 21 times each: Window before Zone, Window before Size, Window before Time, Zone before Size, Zone before Time, Size before Time.

### figure

| Case | Times | Case | Times |
|---|---|---|---|
| 10,000 images | 27 | count of 2 kept | 35 |
| some values are missing | 522 | count of an even number above 2 | 31 |
| a value is 1,000,000,000 | 281 | count of an odd number above 1 | 33 |
| a value is -1,000,000,000 | 131 | mean of 1 kept | 39 |
| no limit | 614 | mean of 2 kept | 24 |
| limit2 is -2,000,000,000 | 271 | mean of an even number above 2 | 35 |
| limit2 is 2,000,000,000 | 121 | mean of an odd number above 1 | 37 |
| limit2 is odd | 394 | largest of 1 kept | 38 |
| limit2 is even | 635 | largest of 2 kept | 27 |
| twice a value is one below limit2 | 124 | largest of an even number above 2 | 36 |
| p is not given, another figure | 260 | largest of an odd number above 1 | 35 |
| p is in its range, another figure | 288 | percentile of 1 kept | 62 |
| p is outside its range, another figure | 548 | percentile of 2 kept | 37 |
| twice a value is limit2 | 344 | percentile of an even number above 2 | 97 |
| twice a value is one above limit2 | 199 | percentile of an odd number above 1 | 75 |
| sum, reason 1, `none` | 23 | sum, without a limit | 71 |
| sum, reason 1, `zero` | 23 | sum, all known are kept | 37 |
| sum, reason 2, `none` | 23 | sum, some are not kept | 27 |
| sum, reason 2, `zero` | 23 | count, without a limit | 51 |
| sum, reason 3, `none` | 23 | count, all known are kept | 38 |
| sum, reason 3, `zero` | 24 | count, some are not kept | 47 |
| count, reason 1, `none` | 23 | mean, without a limit | 56 |
| count, reason 1, `zero` | 23 | mean, all known are kept | 39 |
| count, reason 2, `none` | 23 | mean, some are not kept | 40 |
| count, reason 2, `zero` | 23 | largest, without a limit | 43 |
| count, reason 3, `none` | 23 | largest, all known are kept | 45 |
| count, reason 3, `zero` | 23 | largest, some are not kept | 48 |
| mean, reason 1, `none` | 23 | percentile, without a limit | 82 |
| mean, reason 1, `zero` | 23 | percentile, all known are kept | 63 |
| mean, reason 2, `none` | 23 | percentile, some are not kept | 126 |
| mean, reason 2, `zero` | 23 | the figure is 0 with reason 0 | 145 |
| mean, reason 3, `none` | 23 | the figure is below 0 | 194 |
| mean, reason 3, `zero` | 24 | largest, a tie | 51 |
| largest, reason 1, `none` | 23 | the largest or the smallest sum, 10^13 | 22 |
| largest, reason 1, `zero` | 23 | p is 0 | 42 |
| largest, reason 2, `none` | 23 | p is 100 | 36 |
| largest, reason 2, `zero` | 23 | the median, even | 38 |
| largest, reason 3, `none` | 23 | the median, odd | 37 |
| largest, reason 3, `zero` | 23 | a broken place | 42 |
| percentile, reason 1, `none` | 46 | a broken place, the first value | 58 |
| percentile, reason 1, `zero` | 46 | a broken place, the last value | 37 |
| percentile, reason 2, `none` | 46 | a whole place, two equal values | 34 |
| percentile, reason 2, `zero` | 46 | a whole place, two values that differ | 22 |
| percentile, reason 3, `none` | 46 | percentile with equal values | 154 |
| percentile, reason 3, `zero` | 46 | a is 1 | 578 |
| sum of 1 kept | 34 | a is 100,000 | 134 |
| sum of 2 kept | 24 | b is 1 | 345 |
| sum of an even number above 2 | 52 | b is 100,000 | 151 |
| sum of an odd number above 1 | 25 | a half above 0 goes up | 58 |
| count of 1 kept | 37 | a half below 0 goes up | 27 |

Refused, 21 times each: *Size*: 10,001 images; *Value*: a value 1,000,000,001, a value -1,000,000,001, limit2 -2,000,000,001, limit2 2,000,000,001; *Percent*: p -1, p 101; *Scale*: a 0, a 100,001, b 0, b 100,001.
Two at once, 21 times each: Size before Value, Size before Percent, Size before Scale, Value before Percent, Value before Scale, Percent before Scale.

### figure above another

| Case | Times | Case | Times |
|---|---|---|---|
| the other is missing, reason 1, sum | 46 | the other is a number, sum, a reason of its own | 80 |
| the other is missing, reason 2, sum | 46 | the other is a number, count, a figure | 57 |
| the other is missing, reason 3, sum | 45 | the other is a number, count, a reason of its own | 80 |
| the other is missing, reason 1, count | 46 | the other is a number, mean, a figure | 60 |
| the other is missing, reason 2, count | 46 | the other is a number, mean, a reason of its own | 77 |
| the other is missing, reason 3, count | 45 | the other is a number, largest, a figure | 60 |
| the other is missing, reason 1, mean | 46 | the other is a number, largest, a reason of its own | 77 |
| the other is missing, reason 2, mean | 46 | the other is a number, percentile, a figure | 123 |
| the other is missing, reason 3, mean | 45 | the other is a number, percentile, a reason of its own | 151 |
| the other is missing, reason 1, largest | 46 | the other is a number with reason 0 | 518 |
| the other is missing, reason 2, largest | 46 | the other is a number with reason 1 | 101 |
| the other is missing, reason 3, largest | 45 | the other is a number with reason 2 | 96 |
| the other is missing, reason 1, percentile | 92 | the other is a number with reason 3 | 107 |
| the other is missing, reason 2, percentile | 91 | the other is -2,000,000,000 | 148 |
| the other is missing, reason 3, percentile | 90 | the other is 2,000,000,000 | 61 |
| the other is missing, `no_image` is `none` | 340 | a is 1 | 577 |
| the other is missing, `no_image` is `zero` | 481 | a is 100,000 | 144 |
| the other is missing, `no_value` is `none` | 351 | b is 1 | 376 |
| the other is missing, `no_value` is `zero` | 470 | b is 100,000 | 130 |
| the other is missing, `none_kept` is `none` | 343 | a half above 0 goes up | 60 |
| the other is missing, `none_kept` is `zero` | 478 | a half below 0 goes up | 38 |
| the other is a number, sum, a figure | 57 |  |  |

Refused, 21 times each: *Size*: 10,001 images; *Value*: a value 1,000,000,001, a value -1,000,000,001, the other is -2,000,000,001, the other is 2,000,000,001; *Percent*: p -1, p 101; *Scale*: a 0, a 100,001, b 0, b 100,001.
Two at once, 21 times each: Size before Value, Size before Percent, Size before Scale, Value before Percent, Value before Scale, Percent before Scale.

### class

| Case | Times | Case | Times |
|---|---|---|---|
| zone is -720 | 187 | reason 2, with a class outside the window | 51 |
| zone is 840 | 186 | some images in the window have no class | 79 |
| zone below 0 | 397 | one image with a class | 105 |
| zone is 0 | 370 | `low`, one leader | 79 |
| zone above 0 | 771 | `low`, two leaders | 67 |
| from is 0 | 532 | `low`, more leaders | 44 |
| from is 84,005 | 185 | `low`, one leader with more than one vote | 53 |
| to is 0 | 80 | `low`, a tie with more than one vote | 64 |
| to is 84,005 | 316 | `late`, one leader | 153 |
| from is to | 364 | `late`, two leaders | 173 |
| from is before to | 1174 | `late`, more leaders | 104 |
| an image just before the first moment | 95 | `late`, one leader with more than one vote | 104 |
| an image at the first moment | 246 | `late`, a tie with more than one vote | 178 |
| an image just before the end | 314 | `none`, one leader | 82 |
| an image at the end | 158 | `none`, two leaders | 96 |
| an image at the moment of an empty window | 200 | `none`, more leaders | 47 |
| two images at the same time | 847 | `none`, one leader with more than one vote | 52 |
| two images on one day at different times | 977 | `none`, a tie with more than one vote | 89 |
| no image at all | 99 | the class is 0 | 156 |
| an image at time 0 | 385 | the class is 255 | 60 |
| an image at time 10^13 | 347 | `late`, the latest image is of no leader | 62 |
| 100,000 images | 26 | `late`, the latest image is of one leader | 129 |
| reason 1, images outside only | 377 | `late`, the latest image is of several leaders | 86 |
| reason 1, no image | 99 | `late`, at the latest time also a lower class that is no leader | 36 |
| reason 2, one image | 51 | `late` gives the lowest leader | 170 |
| reason 2, several images | 166 | `late` gives another leader than `low` | 107 |

Refused, 21 times each: *Window*: from is -1, to is 84,006, from and to are 84,006, to is the day before from; *Zone*: zone -721, zone 841; *Size*: 100,001 images; *Time*: a time -1, a time 10^13 + 1; *Class*: a class -1, a class 256, a class 256 outside the window.
Two at once, 21 times each: Window before Zone, Window before Size, Window before Time, Window before Class, Zone before Size, Zone before Time, Zone before Class, Size before Time, Size before Class, Time before Class.

### month

| Case | Times | Case | Times |
|---|---|---|---|
| one month | 576 | a span of 1 in the window | 92 |
| from and to | 563 | a span of 2 in the window | 67 |
| y is 1,970 | 102 | a span of 3 in the window | 82 |
| y is 2,199 | 103 | a span of 4 in the window | 68 |
| m is 1 | 47 | a span of 5 in the window | 85 |
| m is 12 | 40 | a span of 6 in the window | 70 |
| from is 0 | 85 | a span of 7 in the window | 71 |
| from is 84,005 | 61 | a span of 8 in the window | 259 |
| to is 0 | 35 | `start`, reason 1, images outside only | 183 |
| to is 84,005 | 88 | `start`, reason 1, no image | 83 |
| from is to | 128 | `start`, reason 2 | 66 |
| the number of images is 0 | 149 | `days`, reason 1, images outside only | 141 |
| the number of images is 1,000 | 29 | `days`, reason 1, no image | 66 |
| least is 1 | 591 | `days`, reason 2 | 84 |
| least is 366 | 193 | `days`, reason 3 | 137 |
| an image ends where the next begins | 527 | the days are one less than least | 51 |
| a first day is 0 | 73 | the days are exactly least | 57 |
| a first day is 84,005 | 68 | `start` with fewer days than least | 110 |
| a value is -1,000,000 | 107 | `start`, `total`, one image | 48 |
| a value is 1,000,000 | 105 | `start`, `total`, several images | 75 |
| an image goes beyond day 84,005 | 71 | `start`, `mean`, one image | 40 |
| `start`, an image ends on the day before from | 32 | `start`, `mean`, several images | 75 |
| `start`, an image ends on from | 41 | `days`, `total`, one image | 30 |
| `start`, an image begins on from | 76 | `days`, `total`, several images | 44 |
| `start`, an image begins on the last day | 41 | `days`, `mean`, one image | 23 |
| `start`, an image begins on to | 55 | `days`, `mean`, several images | 44 |
| `start`, an image covers the whole window and more | 39 | `start`, `total`, a span below 8 | 54 |
| `start`, an image begins before from and goes on | 207 | `start`, `mean`, a span below 8 | 62 |
| `start`, an image goes on after the window | 175 | the figure is below 0 | 175 |
| `days`, an image ends on the day before from | 44 | some values in the window are missing | 80 |
| `days`, an image ends on from | 30 | a is 1 | 516 |
| `days`, an image begins on from | 82 | a is 100,000 | 90 |
| `days`, an image begins on the last day | 48 | b is 1 | 203 |
| `days`, an image begins on to | 57 | b is 100,000 | 81 |
| `days`, an image covers the whole window and more | 35 | a half above 0 goes up | 29 |
| `days`, an image begins before from and goes on | 198 | a half below 0 goes up | 26 |
| `days`, an image goes on after the window | 153 |  |  |

Refused, 21 times each: *Window*: from is -1, to is 84,006, to is the day before from, m is 0, m is 13, y is 1969, y is 2200, the month of December 2199; *Size*: 1,001 images; *Image*: a span 0, a span 9, a first day -1, a first day 84,006, two overlap by one day, two of the same day, two in the wrong order; *Value*: a value 1,000,001, a value -1,000,001; *Least*: least is 0, `start`, least is 367, `start`, least is 0, `days`, least is 367, `days`; *Scale*: a 0, a 100,001, b 0, b 100,001.
Two at once, 21 times each: Window before Size, Window before Image, Window before Value, Window before Least, Window before Scale, Size before Image, Size before Value, Size before Least, Size before Scale, Image before Value, Image before Least, Image before Scale, Value before Least, Value before Scale, Least before Scale.

### difference

| Case | Times | Case | Times |
|---|---|---|---|
| p is missing | 257 | q is -1,000,000,000 | 104 |
| p is -1 | 245 | both are missing | 118 |
| p is below 0 | 134 | both are 0, `none` | 47 |
| p is 0 | 196 | both are 0, `zero` | 54 |
| p is above 0 | 968 | missing for another reason, `none` | 476 |
| p is 1,000,000,000 | 262 | missing for another reason, `zero` | 472 |
| p is -1,000,000,000 | 96 | p is q and above 0 | 167 |
| q is missing | 257 | the difference is -1,000,000 | 79 |
| q is -1 | 208 | the difference is 1,000,000 | 90 |
| q is below 0 | 137 | the difference is below 0 | 273 |
| q is 0 | 171 | the sum is 0 but one is below 0 | 202 |
| q is above 0 | 1027 | a half above 0 goes up | 82 |
| q is 1,000,000,000 | 193 | a half below 0 goes up | 70 |

Refused, 50 times each: *Value*: p -1,000,000,001, p 1,000,000,001, q -1,000,000,001, q 1,000,000,001.

### speed

| Case | Times | Case | Times |
|---|---|---|---|
| u is missing | 321 | v is -500,000,000 | 88 |
| u is below 0 | 624 | missing | 452 |
| u is 0 | 200 | a whole speed | 500 |
| u is above 0 | 655 | rounded up | 848 |
| u is 500,000,000 | 83 | the square is one above a square | 244 |
| u is -500,000,000 | 81 | the square is one below a square | 116 |
| v is missing | 298 | the speed is 10,000,000 | 280 |
| v is below 0 | 701 | the speed is 10,000,001 | 138 |
| v is 0 | 188 | no wind | 113 |
| v is above 0 | 613 | the largest speed, 707,106,782 | 125 |
| v is 500,000,000 | 80 |  |  |

Refused, 50 times each: *Value*: u -500,000,001, u 500,000,001, v -500,000,001, v 500,000,001.

### valid

| Case | Times | Case | Times |
|---|---|---|---|
| v is -1,000,000,000 | 113 | v is below lo | 357 |
| v is 1,000,000,000 | 278 | v is above hi | 251 |
| lo is -1,000,000,000 | 218 | lo is hi | 604 |
| lo is 1,000,000,000 | 213 | v is one below lo | 217 |
| hi is -1,000,000,000 | 51 | v is lo | 515 |
| hi is 1,000,000,000 | 620 | v is hi | 540 |
| v is missing | 260 | v is one above hi | 183 |
| v stays | 932 |  |  |

Refused, 28 to 29 times each: *Value*: v -1,000,000,001, v 1,000,000,001, lo -1,000,000,001, hi 1,000,000,001, lo is hi + 1, lo and hi are 1,000,000,001, lo and hi are -1,000,000,001.

### gaps

| Case | Times | Case | Times |
|---|---|---|---|
| the number of dates is 1 | 145 | `mean`, a value stays | 308 |
| the number of dates is 1,000 | 30 | `line`, a value stays | 371 |
| the first date is 0 | 393 | `mean`, way 1 | 150 |
| the first date is 84,005 | 56 | `mean`, reason 4 | 403 |
| the last date is 0 | 40 | `line`, way 1 | 131 |
| the last date is 84,005 | 384 | `line` `copy`, way 2 | 50 |
| least is 0 | 88 | `line` `copy`, way 3 | 42 |
| least is 10 | 67 | `line` `none`, reason 5 | 75 |
| before is 0 | 188 | `line`, reason 4 | 367 |
| before is 400 | 107 | `mean`, a gap beside a date that was filled | 99 |
| after is 0 | 183 | `line`, a gap beside a date that was filled | 72 |
| after is 400 | 106 | the mean of one value | 107 |
| reach is 0 | 169 | the mean of two values | 51 |
| reach is 400 | 148 | the mean of more values | 40 |
| no marks | 645 | a known value exactly `before` days earlier | 48 |
| marks | 536 | a known value one day more than `before` earlier | 43 |
| a value is -1,000,000,000 | 144 | a known value exactly `after` days later | 48 |
| a value is 1,000,000,000 | 126 | a known value one day less than `after` later | 22 |
| a mark is 0 | 272 | the next value before is exactly `reach` away | 105 |
| a mark is 10 | 278 | the next value before is one day more than `reach` away | 26 |
| a mark below least | 232 | the next value after is exactly `reach` away | 102 |
| a mark below least, no value | 284 | the next value after is one day more than `reach` away | 21 |
| a mark at least | 67 | no known value before | 361 |
| a mark at least, no value | 87 | no known value after | 376 |
| a mark above least | 205 | several known values before within reach | 51 |
| a mark above least, no value | 250 | several known values after within reach | 49 |
| `mean`, `reach` not given | 282 | a line over days is 2 | 46 |
| `mean`, `reach` in the range | 147 | a line over days is 800 | 34 |
| `mean`, `reach` outside the range | 144 | a is 1 | 438 |
| `line`, `before` and `after` not given | 335 | a is 100,000 | 93 |
| `line`, `before` and `after` in the range | 139 | b is 1 | 231 |
| `line`, `before` and `after` outside the range | 134 | b is 100,000 | 100 |
| no gap | 179 | a half above 0 goes up | 104 |
| no known value | 502 | a half below 0 goes up | 94 |

Refused, 21 times each: *Size*: no date, 1,001 dates; *Date*: a day -1, a day 84,006, two equal dates, a date before the one before it; *Value*: a value 1,000,000,001, a value -1,000,000,001; *Mark*: a mark -1, a mark -1 of a gap, a mark 11, a mark 11 of a gap, least is -1, least is 11; *Reach*: before -1, before 401, after -1, after 401, reach -1, reach 401; *Scale*: a 0, a 100,001, b 0, b 100,001.
Two at once, 21 times each: Size before Date, Size before Value, Size before Mark, Size before Reach, Size before Scale, Date before Value, Date before Mark, Date before Reach, Date before Scale, Value before Mark, Value before Reach, Value before Scale, Mark before Reach, Mark before Scale, Reach before Scale.

Not reached: the cases of `ValueError`, and more than two faults in one question.


## From the stored numbers of the images (rule 1, section 6b)

Three more files. They follow the words of section 6b, and change nothing in the files above.

- `from_stored.py`: `answer(question)` for `figures from images` and `months from images`, put together from the functions of `images.py`.
- `examples_stored.py`: the examples 37 to 44 of the rule, and more that were worked out by hand. 59 checks, all agree.
- `made_up_stored.py [SEED [COUNT [KIND]]]`: made-up questions of the kinds `figures` and `months`, and how often they reach each case. 2,000 questions take about 4 seconds for `figures` and 2 for `months`, with 45 MB of memory.
- `made_up_stored.py SEED COUNT KIND --write`: one line of JSON for each question with its answer. `figures` has about 35 MB, `months` 7 MB.
- `made_up_stored.py --long [--write]`: ten questions with the longest lists (`long_lists`), 100,000 and 100,001 images. About 3 seconds and 17 MB.

In Python, `questions(kind, seed, count)` gives (question, answer, names of cases). Each answer is worked out a second time, by code in `made_up_stored.py` that calls neither `images.py` nor `from_stored.py`, and the program stops at a difference. With `check=False` it does not stop, and gives what `from_stored.answer` says, so that a mistake can be planted there. The second way also finds all refusals that hold, so a question with one fault has only that one, and a question with two has only those two.

### The form

As above: members are found by their names, missing is `null`, a refusal is `{"refused": NAME}`. The names are `Window`, `Zone`, `Size`, `Time`, `Value`, `Percent`, `Scale`, and for months `Window`, `Size`, `Image`, `Value`, `Least`, `Scale`, `Weight`.

```
[{"question": "figures from images", "way": ["months", 1970, 1, 2], "zone": 0, "images": [[86400000, 1000], [172800000, 3000]], "step": ["nothing"], "what": "sum", "p": null, "no_image": "none", "no_value": "none", "none_kept": "none", "a": 1, "b": 1, "other": {"start": 0, "end": 59, "what": "percentile", "p": 50, "limit2": 500}}, {"windows": [[0, 31], [31, 59]], "other": [4000, 0, 2, 2, 2], "figures": [[3000, 0, 2, 2, 1], [null, 1, 0, 0, 0]]}]
[{"question": "months from images", "way": ["months", 1970, 1, 1], "weights": [1, 1], "images": [[0, 8, [4, 5]]], "step": ["nothing"], "by": "days", "what": "total", "least": 1, "a": 1, "b": 10, "cell_a": 1, "cell_b": 10}, {"windows": [[0, 31]], "cells": [[0, 0, 2, 2, [[0, 0, 1, 8], [1, 0, 1, 8]]]]}]
```

`figures from images`, the question:

| Member | What it holds |
|---|---|
| `way` | as for `windows`: `["one", from, to]`, `["months", y, m, n]`, `["year", y]`, `["steps", A, B, S, L, end]` |
| `zone` | minutes |
| `images` | a list, in any order, of `[time, x]` for the steps `nothing` and `valid`, and `[time, x, y]` for `difference` (near, red) and `speed` (u, v). x and y can be `null` |
| `step` | `["nothing"]`, `["difference", both]`, `["speed"]` or `["valid", lo, hi]` |
| `what`, `p`, `no_image`, `no_value`, `none_kept`, `a`, `b` | as for `figure`. When `what` is not `percentile`, `p` is `null` or any number, and is not looked at |
| `limit2` or `other` | one of the two is there. `limit2` is a number or `"no limit"`. `other` is an object with `start`, `end`, `what`, `p` (as above) and `limit2` |

The answer: `windows`, a list of `[from, to]`; `other`, `[value, reason, images, known, kept]`, or `null` when the question has no `other`; `figures`, for each window `[value, reason, images, known, kept]`.

`months from images`, the question:

| Member | What it holds |
|---|---|
| `way` | as above. The zone is 0 and is no member |
| `weights` | one for each pixel |
| `images` | a list, in the order of time, of `[first day, span, [x, ...]]` with a number or `null` for each pixel |
| `step` | `["nothing"]` or `["valid", lo, hi]` |
| `by`, `what`, `least`, `a`, `b` | as for `month` |
| `cell_a`, `cell_b` | the second scale |

The answer: `windows`; `cells`, for each window `[figure, reason, number of known pixels, K, [[value, reason, n, C], ...]]`, the last a list with one entry for each pixel.

A question that is none of the rule stops with `ValueError`: a word that is no choice, both or none of `limit2` and `other`, or a list of another length than it has to have. The made-up questions have none.

### Where the words were wrong or open

The rule has been changed since: it says in point 1 that a mean is rounded to half a unit, and in the points 2 to 6 what was read here.

All figures of the examples 37 to 44 come out. The words are followed as they stand, also in 1.

1. **The limit of `other` is rounded before it is used.** By step 3 its figure is given "with `a` = 2 and `b` = 1", so twice a mean is rounded to a whole number. This is against section 1, "Rounding happens once, when an answer is given out". Smallest case: four images 1, 2, 2, 2 in one window, `count`, `other` the `mean` of the same window. The mean is 1.75. Twice that is 3.5 and is given as 4, so the limit is 2, no image is kept, and the reason is 3. With the exact mean the count is 3. A percentile and a largest value are never changed, so 167 is not touched. Sentence: "The limit is the exact figure of `other`; only what is given out is rounded." Or, to keep the rule: "With `mean` the limit is thereby rounded to a half of the unit, a quarter going up."
2. **Example 42 names no `step`.** Its cell needs `valid` with a `hi` below 32,761. With `nothing` the second pixel is 32,961 with n = 2, and the cell is 840. Read: `valid` 0 to 32,700, as in 41. It also names no `by` and no `least`: both choices of `by` give its figures with a `least` up to 8. Sentence: "January, `valid` 0 to 32,700, `days` with `least` 1, `total`, ...".
3. **167 with "`limit2` 1 mm"** ("How it is asked"). `limit2` is twice the limit, so with thousandths of a mm it is 2,000 and not 1,000. Sentence: "with a limit of 1 mm, which is a `limit2` of 2 mm".
4. **"The cell is the pixel"** holds for the figure and not for the reason. Smallest case: one pixel, one image in the window, its number `M`. The pixel has the reason 2 and the cell the reason 1. A pixel with too few days has 3. Sentence: "the figure of the cell is that of the pixel; when it is missing the cell has the reason 1, whatever that of the pixel is".
5. **The zone of `other`** is not said. Read: that of the question. Smallest case: `other` from day 3 to 4, one image at midnight UTC of day 4, `zone` -300: it is in. Sentence: "`zone` holds for the window of `other` too."
6. **K when no pixel is known** is not said. Read: 0, the sum of nothing.
7. **`Size` before `Time`.** An image at the time -1 can lie in a window with a `zone` above 0. Read: it counts for the 10,000, so 10,001 of them are *Size*. The words allow this, and it needs no change. A window that `fit` leaves out is no window, so its images are not counted.

### What the made-up questions reach

Each case of the list occurs at least 20 times in 2,000 questions of its kind for the seeds 1 to 10. `made_up_stored.py 1` prints all of them. A question without a fault is mostly made for the case that was seen least so far, so a question depends on the seed, its kind and the questions before it. The first questions are the same for every `COUNT`.

- *Both kinds*: each way to give windows and each `end`; no window, one, several, 1,000; an empty window; windows that overlap; images in no window, in one, in several; the ends of `a` and `b`; halves above and below 0.
- *figures*: each `step` with each stored number there or missing; numbers below 0 and 0 and 0 with both choices; `valid` at and beside both ends; images at the first and the last moment of a window and one millisecond outside, for the windows and for `other`; 10,000 images in a window and in that of `other`; each kind of limit with each figure and each reason with each choice; `other` missing for each reason; twice a value one below, at and one above the limit, for `limit2` and `other`; the case of 1 above, 31 times.
- *months*: each `by` with each `what`; images over both ends of a window; pixels without a figure for each reason, and for different ones in one cell; no pixel known; 1,000 pixels; 1,000 images; days exactly `least`; weights that put the cell on a half, and less than a millionth above and below it; scales alike and different; cells that would be different with equal weights, with the weights of all pixels, or with the pixels rounded first.
- *Refused*, 21 times or more: each fault; each two refusals at once; and each refusal with other images, with no image, with images that are all outside every window, and with no number there but the faulty one, where that can be. The last three leave a stored number, a `limit2`, a p, a scale, a `least` or a weight without effect. This is for each name and not for each single fault. When it is the way that is at fault, or the number of windows, "outside" is meant for the windows that the question had before.

38 mistakes were planted in `from_stored.py`, such as another `zone` for `other`, a choice of the question used for `other`, or the pixels rounded first. 37 are caught in 2,000 questions with the seed 1. The other one changes no answer.

Not tested: `ValueError`; more than two refusals at once; 1,000 pixels with 1,000 images; and 1,000 windows with many images but for one of the ten long questions.
