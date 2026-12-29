# A plain program for the scores of a season against past years

It follows the words of `experiments/coverage/images/rule_7.md` and nothing else: the rain of a window against past years (section 2, the SPI), the mean of the scores of the cells (section 2b), and the greenness of a window against past years (section 3, the VCI). It is a test for other programs: it is not verification and proves nothing. All numbers of `image_scores.py` are whole numbers or exact fractions, and none is a floating-point number.

- `image_scores.py`: the rule. `answer(question)` takes any question. `may_be_undecided(question)` says where the rule allows reason 5.
- `examples.py`: the 41 worked examples with their figures, two figures of the text of section 2, and the bounds of the gamma and the normal distribution against those of `made_up.py`. 123 checks, all agree.
- `made_up.py [SEED [COUNT [KIND]]]`: made-up questions, and how often they reach each case. The kinds are `gamma` and `deviation` for the question `rain`, `cells` for the mean of the scores of the cells, and `greenness`. It ends with an error when a case is too seldom, or when an answer is not the one it works out itself.
- `made_up.py SEED COUNT KIND --write`: the same questions with their answers as text, in the form below.

Run in this folder with `../../.tools/venv/bin/python`. Only the standard library is used, and no code of other folders.

**For a comparison.** `made_up.made(kind, seed, count)` gives `(question, cases, answer)`, all from `made_up.py` alone, which does not import `image_scores.py` for it. `made_up.questions(kind, seed, count, answer)` gives `(question, answer(question), cases)` for any function `answer`, and compares nothing. `made_up.large(seed)` gives `(name, question, answer)` for fourteen questions with long lists. Both programs have one author, so a wrong reading of the words would be in both.

## The gamma method, and reason 5

| | `image_scores.py`, with bounds | `made_up.py`, with decimal numbers of 75 digits |
|---|---|---|
| logarithms | one, of the exact fraction m^w / (the product of the wet totals), by the series of artanh | one for each total, added up |
| gamma distribution | a series of terms above 0. From a shape of 10,000 on a series around the mean | two continued fractions. From a shape of 20,000 on an integral by the tanh-sinh rule |
| normal distribution | a series of terms above 0 | a continued fraction |
| the answer | the largest k with N(e) ≤ H, by halving | z itself by Newton's method, then rounded |

Neither needs the function Γ. The argument for each bound stands in `image_scores.py` at its function. The bounds are made closer until they decide, so the program always gives k in every question that was tried, and **has never given reason 5**. The first 96 bits were always enough. With a copy that begins at 20 bits the 2,000 answers of `gamma` with seed 1 were the same. It would give reason 5 only when 3,072 bits do not decide, and no such question is known.

Another program may give `M` with reason 5 where `may_be_undecided(question)` is true. In `made_up.py` such a question has the case `reason 5 is allowed`, which is 308 of 2,000. Anywhere else reason 5 is a fault.

**Shapes.** The answers are right for every shape that the ranges allow. The smallest is about 0.0495: 199 totals of 1 and one of 3.66 · 10^21. The largest is about 2.7 · 10^45: 200 totals of 3.66 · 10^21 of which one is smaller by 1. Both are in `large`. A question takes less than 0.1 s at each shape, but for the reading of the lists.

`made_up.py` has estimates in place of bounds. It stops when N(e) is nearer than 10^-35 to H, which has not happened.

## The form of a question and of an answer

One line of JSON for each question: a list of two objects, the question and its answer. Every number is a whole number without a point or an exponent. **A total can be 3.66 · 10^21 and a score of `deviation` more than 10^18**, beyond 64 bits, so they have to be read or worked out as whole numbers of any length. Missing (`M`) is `null`. Words are in double quotes and are those of the rule. The members of an object are found by their names. Their order says nothing. The order of a list does.

```
[{"question": "rain", "weights": [1], "days": [[0, [10]], [1, [20]], [2, [30]], [3, [5]]], "now": [3, 4], "past": [[0, 1], [1, 2], [2, 3]], "method": "gamma", "least": 3, "spread": "n", "flat": "none", "a": 100, "b": 1}, {"score": -246, "reason": 0, "there": 3, "wet": 3}]
[{"question": "rain", "weights": [1, 3], "days": [[2, [1, null]]], "now": [2, 3], "past": [[0, 1]], "method": "deviation", "least": 3, "spread": "n-1", "flat": "zero", "a": 1, "b": 1}, {"score": null, "reason": 1, "there": 0, "wet": 0}]
[{"question": "cells", "weights": [3, 1], "days": [[0, [2, 5]], [1, [4, 5]], [2, [9, 9]]], "now": [2, 3], "past": [[0, 1], [1, 2]], "least": 2, "spread": "n", "flat": "zero", "short": "leave", "fine": 1000000000000, "a": 100, "b": 1}, {"mean": 450, "reason": 0, "weight": 4, "flat": 1}]
[{"question": "greenness", "weights": [1], "images": [0, 8, 16], "pixels": [[[2, 3, 2, 0], [1, 4, 1, 0], [3, 7, null, 0]]], "windows": [[0, 8], [8, 16], [16, 24]], "inside": 4, "third": "shortwave", "lo": 0, "hi": 16000, "zero": "none", "clouds": "last", "figure": "largest", "past_clouds": "count", "least": 2, "flat": "none", "one": "other", "gone": "leave", "round": "down", "a": 100, "b": 1}, {"vci": 5000, "reason": 0, "weight": 1, "cloudy": 0}]
[{"question": "rain", "weights": [1], "days": [], "now": [5, 5], "past": [[0, 1]], "method": "gamma", "least": 3, "spread": "n", "flat": "none", "a": 1, "b": 1}, {"refused": "Window"}]
```

A question that is refused has the answer `{"refused": NAME}` and nothing else.

**`rain`**

- `weights`: a number for each cell.
- `days`: a list of `[day, [the rain of each cell]]`, a rain a number or `null`.
- `now`: a window `[d, e]`. `past`: a list of windows.
- `method`: `gamma` or `deviation`. `spread`: `n` or `n-1`, there for `gamma` too, where it has no effect. `flat`: `none` or `zero`, also there for `gamma` without an effect. `least`, `a`, `b`.
- The answer: `score`, a number or `null`; `reason`, 0 to 5; `there`, the number of past totals that are there; `wet`, the number of those above 0.
- NAME: `Size`, `Window`, `Day`, `Rain`, `Weight`, `Least`, `Scale`.

**`cells`**, the mean of the scores of the cells

- `weights`, `days`, `now`, `past`, `least`, `spread`, `flat`, `a`, `b` as for `rain`. There is no `method`.
- `short`: `leave` or `none`. `fine`: a number from 1 to 10^12.
- The answer: `mean`, a number or `null`; `reason`, 0 to 2; `weight`, the K of the rule; `flat`, the weight of the flat cells. So `flat` is a word in the question and a number in the answer.
- NAME: as for `rain`. `fine` out of its range is `Scale`.

**`greenness`**

- `weights`: a number for each pixel, 0 for one without cropland. An area without cropland has the weight 0 for all its pixels. In `rain` and `cells` a weight is 1 or more. `images`: the first day of each image.
- `pixels`: for each pixel a list with `[red, near infrared, third band, quality]` for each image, each a number or `null`.
- `windows`: a list of windows, the season last. `inside`: a number, or `"start"`.
- `third`, `lo`, `hi`, `zero`, `clouds`, `figure`, `past_clouds` (with `_`), `least`, `flat`, `one`, `gone`, `round`, `a`, `b`, with the words of the rule. `gone` is `leave`, `zero` or `always`.
- The answer: `vci`, a number or `null`; `reason`, 0 or 1; `weight`, the K of the rule; `cloudy`, the cloudy weight.
- NAME: `Size`, `Window`, `Day`, `Band`, `Quality`, `Weight`, `Least`, `Scale`.

A word that is no choice, or lists that should have one length and have not, stop the program with `ValueError`. `made_up.py` asks none.

## Where the words are wrong

No figure of an answer in the examples is wrong. These sentences have been corrected in the rule since:

1. **"0 to 100,000 days of rain"** (section 2). The days are from 0 to 84,004 and each is later than the one before, so there are at most 84,005. A list of 84,006 to 100,000 days is always refused with *Day*. It would be right to say: "0 to 84,005 days of rain". Then such a list is *Size*, as one of 100,001 is.

2. **The scale of a cell** (section 2b, step 1). The score of a cell is "the answer of section 2" with the scale `fine` / 1, and only the limit `a` ≤ 1,000 · `b` is lifted. Section 2 also has `a` up to 10^9, by "Scale" in section 1, so with `fine` = 10^12 the inner question would be refused. Read: no limit of the scale is asked for there. It would be right to say: "The limits of the scale are not asked for here."
3. **"An answer is rounded once, when it is given out"** (section 1). In section 2b each cell is rounded before. The section says so and why. A word in section 1 would do: "but for section 2b".

## Where the words left something open

Both sentences have been written into the rule since, as they were read here.

1. **Is a season cloudy for an index without a value?** (section 3, step 4). With `last`, "else, with `last`, of all of them, and the window is *cloudy*" also holds when "them" are none. Smallest case: one pixel, one window, one clear image with red 3, near infrared 7 and the third band `M`, `least` 1, `flat` = `zero`. The first index gives 0. The second has no image with a value. The cloudy weight is 0 or 1. Read: 0, as a missing window is not cloudy. Example 12 is such a case, but gives only the 5000. A sentence that decides it: "Without an image that has a value the window is missing, and it is not cloudy."
2. **Does an index count as cloudy when it has a value of the season, but no condition?** (section 3, "Answer"). Smallest case: one pixel, one window from 0 to 16, two images: a clear one with 3, 7, `M` and one of quality 1 with 3, 7, 3. `past clouds` = `leave`, `least` 1, `flat` = `zero`, `one` = `other`. The first index is clear and gives 0. The second is cloudy, and its range is empty. Read as it is written, "for at least one index": the cloudy weight is 1, though no cloudy value stands behind the 0. A sentence that decides it: "... whose season was cloudy for at least one index, also for one without a condition."

## Read as written, and perhaps not meant

- **A flat range below the season** (step 5). Past 0.2 clear, season 0.6 cloudy, `past clouds` = `leave`, `least` 1, `flat` = `zero`: the range is the one number 0.2, so the condition is 0, the worst, for a season that is greener than all of the range. The next sentence would cut it to 1. If 0 is meant only for a season that is equal to the range, the words have to say so.
- **Windows that are the same count each for itself**, in n, w and `least`, and in the range.

## The mean of the scores of the cells

The score of a cell is t, a whole number, and it is found without a floating-point number for each `fine`. `image_scores.py` takes the whole root of 4 · (z · `fine`)², which is a fraction. `made_up.py` looks for the largest k by halving, and compares squares as the rule does. After that all is exact: one adds fractions, the other whole numbers over one number. A cell is flat where section 2 gives reason 4 with `flat` = `none`.

## What the made-up questions reach

`gamma` has 176 cases, `deviation` 158, `cells` 184 and `greenness` 443. Each occurs at least 20 times in 2,000 questions for the seeds 1 to 10, and all answers of the two programs agree there. About 875 of 2,000 questions of `gamma` and of `deviation` are refused, 917 of `cells`, and 1,057 of `greenness`. The program prints every case with its number.

- *Refusals.* Each fault, each two refusals at once in their order, and each refusal with each choice of the other arguments. Beside them: 201 past windows without a day of rain, a rain out of range beside `M` or on a day of no window, a band out of range in an image with three bands or two missing.
- *Halves, `deviation`.* z · a / b on a half above and below 0, for `n` and `n-1`, and beside one.
- *Halves, `gamma`.* `a` and `b` are chosen so that some N(e) comes near H. With seed 1 the nearest was 3.8 · 10^-22. Of 883 scores, 88 were nearer than 10^-12, 65 were from there to 10^-11, and 97 from there to 10^-9, on both sides.
- *Shapes.* From 0.05 to beyond 10^20, with some on each side of 1 and of 10,000.
- *Greenness.* Just enough days inside and one too few, at the beginning, at the end and in a window shorter than an image. Each digit of the quality number that is looked at, alone. Each way for a value to be missing. Conditions cut at 0 and at 1.

**`cells`**, seed 1. "Decides" says that the other choice, or the other way to round, gives another answer.

| Case | in 2,000 questions |
|---|---|
| some cells have no score, `short` = `leave` / `none` | 148 / 101 |
| no cell has a score, `leave` / `none` | 102 / 92 |
| a flat cell beside another, where `flat` = `none` / `zero` decides the mean | 33 / 51 |
| all cells are flat, `none` / `zero` | 32 / 30 |
| a flat past, but x is missing, `none` / `zero` | 27 / 26 |
| a flat past, but a past window is missing, `none` / `zero` | 33 / 28 |
| a flat past, but they are fewer than `least`, `none` / `zero` | 32 / 30 |
| the weights decide | 296 |
| the mean is a half above / below 0 | 51 / 47 |
| the score of a cell is a half above / below 0, and this decides the mean | 46 / 45 |
| the rounding of a cell decides the mean, `fine` = 1 / between / 10^12 | 44 / 37 / 65 |
| two past windows, where `n` / `n-1` decides | 66 / 69 |
| the other `spread` gives another mean, `n` / `n-1` | 243 / 257 |
| rounded before the scale it would be another mean, to a whole number / to 1 / `fine` | 448 / 128 |
| a cell is dry in all past years, x is 0, `none` / `zero` | 37 / 36 |
| a cell is dry in all past years, x is above 0, `none` / `zero` | 32 / 21 |

*Section 2 and section 3 beside this*, seed 1. `deviation`: two past windows where `n` decides 54 times, and `n-1` 74 times. All past totals equal with `flat` = `zero`: x is the same 27 times and another 42 times. `greenness`: the answer is a half with `down` 115 times, and with `nearest` 102 times. No pixel with a weight has a condition: at least 41 times for each value of `gone`, with weights that are all 1 and with others.

**Pixels without cropland**, `greenness`, seed 1. A pixel of weight 0 changes no answer, so many questions have one more.

| Case | in 2,000 questions |
|---|---|
| all weights are 0, and a pixel has a condition, `leave` / `zero` / `always` | 26 / 28 / 31 |
| all weights are 0, and no pixel has a condition / there is no image | 56 / 24 |
| a pixel of weight 0 with a condition beside one that counts, `leave` / `zero` / `always` | 33 / 41 / 34 |
| the same where none counts, so K = 0 | 44 / 26 / 24 |
| a pixel of weight 0 without a condition beside one that counts, `leave` / `zero` / `always` | 43 / 47 / 47 |
| the same where none counts | 83 / 82 / 97 |
| a pixel of weight 0 with a cloudy season, beside one that counts / where none counts | 69 / 32 |
| with the weight 1 for it the VCI would be another: with a condition / with a cloudy season / without a condition | 123 / 56 / 43 |
| a band, or a quality, out of its range at a pixel of weight 0, below / above | 21 / 21 each |

*Planted faults.* 45 wrong copies of `image_scores.py` were each asked the 2,000 questions of a kind with seed 1. Each was found. The fewest wrong answers were 11, for a `flat` that also acts on `gamma`, and 15, for a cell with a floating-point root.

28 more were planted for the weight 0 and for `cells`, and each was found, with 33 wrong answers of 2,000 or more. The 45 above were asked an earlier set of questions of `cells` and `greenness`.

**What is not tested.** `ValueError`. Reason 5 as an answer. A distance of exactly 10^-12. 100,000,000 rains, which are 1,000 cells on each day: the largest table in `large` is 735 days of 1,000 cells.
