# A plain program for labels by limits, by votes, by steps and by the nearest centre

It follows the words of `experiments/coverage/images/rule_4.md` and nothing else: a vote from a figure (section 2), votes counted (3), a label by steps (4), the nearest centre (5), water of a year (7) and trees of a year (8). It is a test for other programs: it is not verification and proves nothing. All numbers are whole numbers.

- `image_labels.py`: the rule. `answer(question)` takes any question.
- `examples.py`: the 44 worked examples with all their figures. 133 checks, all agree. The steps of the entries 87 to 90 and 92 stand there as lists.
- `made_up.py [SEED [COUNT [KIND]]]`: made-up questions, and how often they reach each case. It ends with an error when a case is too seldom, or when the answer to a built-in fault is another refusal. It also works out votes and nearest centres a second way: for `sure` each missing vote is tried as yes and as no. 2,000 questions of each of the six kinds take about 3 seconds.
- `made_up.py SEED COUNT KIND --write`: the same questions with their answers as text, in the form below.

Run in this folder with `../../.tools/venv/bin/python`. Only the standard library is used, and no code of other folders. How a figure or a vote comes from images (section 6, and the end of 7) is not in this program: figures, votes and classes are inputs.

## The form of a question and of an answer

One line of JSON for each question: a list of two objects, the question and its answer. Every number is a whole number without a point or an exponent, and none is beyond 64 bits. Missing (`M`) is `null`. Words are in double quotes and are those of the rule. The members of an object are found by their names. Their order says nothing. The order of a list does, and places are counted from 1.

```
[{"question": "vote", "v": 7, "ranges": [[6, 6], [13, 13]]}, {"vote": 0}]
[{"question": "votes", "votes": [1, 1, 0, null], "needs": [3, 3, 3, 3], "gap": "sure"}, {"answer": null, "reason": 4, "yes": 2, "no": 1, "missing": 1, "need": 3}]
[{"question": "steps", "start": 0, "figures": [6, null], "steps": [[[0], 1, "equal", 6, 1, "drop"], [[1], 2, "above", 250000, 0, "stay"]]}, {"label": 1, "last": 1, "states": [2, 3], "distances": [0, null]}]
[{"question": "centre", "series": [2, 4, 6], "centres": [[8, [2, 4, 5]], [9, [2, 4, 7]]], "leave": [10], "least": 3}, {"class": 8, "reason": 0, "place": 1, "D": 1, "next class": 9, "next D": 1, "k": 3}]
[{"question": "water", "radar": [1, 1, 1, 0], "wet": [1, 1, 0, 0, 0, 0, 0, 1], "index": 200000, "gap": "skip", "dry": "drop"}, {"label": 3, "last": 2, "states": [2, 2, 1, 1], "distances": [0, 0, -1, 50000], "seasons": [1, 1, 0]}]
[{"question": "trees", "y": 2014, "glc0": 60, "glc1": 10, "world": null, "sat": null, "last": 2022, "from_world": 2015, "from_sat": 2017, "needs": [1, 2, 2], "bands": "all", "gap": "no"}, {"answer": 1, "reason": 0, "yes": 1, "no": 0, "missing": 0, "need": 1, "products": [1, "out", "out"]}]
[{"question": "votes", "votes": [2], "needs": [0], "gap": "no"}, {"refused": "Need"}]
```

A question that is refused has the answer `{"refused": NAME}` and nothing else.

| `question` | Members of the question | Members of the answer | NAME |
|---|---|---|---|
| `vote` | `v`: a number or `null`; `ranges`: a list of `[from, to]` | `vote`: 1, 0 or `null` | `Size`, `Range`, `Value` |
| `votes` | `votes`: a list of 1, 0 or `null`; `needs`: as many numbers; `gap`: `no`, `skip`, `sure` or `all` | `answer`: 1, 0 or `null`; `reason`, `yes`, `no`, `missing`; `need`: a number or `null` | `Size`, `Need`, `Vote` |
| `steps` | `start`: a label or `null`; `figures`: a list of numbers or `null`; `steps`: a list of `[among, figure, test, limit, to, gap]`, `among` a list of labels, `figure` a place, `test` one of `below`, `most`, `above`, `least`, `equal`, `gap` `stay` or `drop` | `label`: a label or `null`; `last`; `states`: a number for each step; `distances`: a number or `null` for each step | `Size`, `Label`, `Figure`, `Step` |
| `centre` | `series`: n numbers or `null`; `centres`: a list of `[class, numbers]`, with n numbers or `null`; `leave`: a list of classes; `least` | `class`, `reason`, `place`, `D`, `next class`, `next D`, `k`. All but `reason` and `k` can be `null` | `Size`, `Class`, `Value`, `Least` |
| `water` | `radar`: 4 votes; `wet`: 8 votes, November to June; `index`: a number or `null`; `gap` as in `votes`; `dry`: `drop` or `stay` | as `steps`, for the four steps, and `seasons`: kharif, rabi and zaid, each 1, 0 or `null` | `Vote`, `Figure` |
| `trees` | `y`; `glc0`, `glc1`, `world`, `sat`: a class or `null`; `last`, `from_world`, `from_sat`; `needs`: three numbers; `bands`, `gap` as `gap` in `votes` | as `votes`, and `products`: GLC, World and IndiaSat, each 1, 0, `null` or `"out"` | `Year`, `Class`, `Need` |

The text of 2,000 questions has 89 MB for `centre`, which has lists of 1,000 centres with 1,000 dates, and less than 2 MB for each other kind.

A word that is no choice, or a list with another length that has no refusal (a centre with another number of dates than the series, `radar`, `wet` or the `needs` of `trees`), stops the program with `ValueError`. `made_up.py` asks none.

## Where the words contradict themselves

No worked example is wrong. One sentence does not fit the rest:

1. **A missing figure "does nothing"** (section 6, below the table): "A step whose figure comes from an empty list of images gets `M`, and so does nothing." That holds for `gap` = `stay` only. Step 1 of 88 and the step of 89 have `drop`, and there the label becomes `M`. Smallest case: 89 with `usual` = `M` gives `M` with state 4 (section 4, and example 21), and not 0. Read: section 4 and the examples.

## Where the words leave something open

1. **257 labels in `among`, or 257 classes in `leave`** (sections 4 and 5). Such a list has one twice, and one that is there twice "means the same as once". Read: entries are counted as they are given, as rule_3.md says for its lists, so *Step* and *Size*.
2. **The year of Dynamic World** (sections 6 and 8). `usual` is taken from 1 July to 30 June without that last day, and `world` from 1 July to 1 July, so with 30 June. Both may be what the code does, but the rule does not say that they differ on purpose. Classes are inputs here, so no answer of this program depends on it.
3. **The size of a difference** (section 1): "can be -10^12". It can be from -2 · 10^12 to 2 · 10^12, as example 27 shows for one end. Read: no limit is meant.

## What the made-up questions reach

In 2,000 questions of each kind with seed 1 (`made_up.py 1`). Each case occurs at least 20 times for the seeds 1 to 9. For seed 10 one case of `trees` occurs 15 times. The made-up questions run every line of `image_labels.py` but those for `ValueError`. *The seasons are 1 0 M* means kharif 1, rabi 0, zaid `M`.

### vote

| Case | Times | Case | Times |
|---|---|---|---|
| the vote is 0 | 853 | from is to | 952 |
| the vote is 1 | 748 | v is from | 475 |
| the vote is M | 147 | v is to | 429 |
| v is -1,000,000,000,000 | 210 | v is one below from, the vote is 0 | 256 |
| v is 1,000,000,000,000 | 270 | v is one above to, the vote is 0 | 201 |
| the number of ranges is 1 | 700 | v is in two ranges | 214 |
| the number of ranges is 20 | 349 | v is in the first range only | 112 |
| from is -1,000,000,000,000 | 550 | v is in the last range only | 93 |
| from is 1,000,000,000,000 | 544 | v is in a middle range only | 93 |
| to is -1,000,000,000,000 | 229 | v is between two ranges | 224 |
| to is 1,000,000,000,000 | 757 |  |  |

Refused, 21 times each: *Size*: no range; 21 ranges. *Range*: from -10^12 - 1; to 10^12 + 1; from and to 10^12 + 1; from and to -10^12 - 1; from is to + 1. *Value*: v -1,000,000,000,001; v 1,000,000,000,001.

Two at once, 21 times each: Size before Range, Size before Value, Range before Value.

### votes

| Case | Times | Case | Times |
|---|---|---|---|
| the number of votes is 0 | 152 | `sure`, some votes are missing | 211 |
| the number of votes is 100 | 148 | `sure`, all votes are missing | 63 |
| the number of votes is 1 | 152 | `sure`, as many yes as needed | 75 |
| an entry of `needs` is 1 | 768 | `sure`, one yes too few | 70 |
| an entry of `needs` is 100 | 153 | `all`, the answer is 0 | 74 |
| `no`, the answer is 0 | 313 | `all`, the answer is 1 | 60 |
| `no`, the answer is 1 | 97 | `all`, reason 1 | 38 |
| `no`, reason 1 | 38 | `all`, no vote is missing | 134 |
| `no`, no vote is missing | 137 | `all`, some votes are missing | 187 |
| `no`, some votes are missing | 195 | `all`, all votes are missing | 88 |
| `no`, all votes are missing | 78 | `all`, as many yes as needed | 58 |
| `no`, as many yes as needed | 91 | `all`, one yes too few | 63 |
| `no`, one yes too few | 181 | `skip`, reason 2 | 72 |
| `skip`, the answer is 0 | 255 | `all`, reason 3 | 275 |
| `skip`, the answer is 1 | 83 | `sure`, reason 4 | 178 |
| `skip`, reason 1 | 38 | the need is above the number of votes | 285 |
| `skip`, no vote is missing | 131 | `sure`, votes missing, as many yes as needed without the missing | 25 |
| `skip`, some votes are missing | 207 | `sure`, votes missing, one short, and one is missing or more | 141 |
| `skip`, all votes are missing | 72 | `sure`, votes missing, as many yes as needed with all the missing | 99 |
| `skip`, as many yes as needed | 74 | `sure`, votes missing, one short with all the missing | 59 |
| `skip`, one yes too few | 175 | `skip`, another need than for all votes | 80 |
| `sure`, the answer is 0 | 148 | `skip`, another answer than with the need for all votes | 28 |
| `sure`, the answer is 1 | 83 | `skip`, another answer than with `no` | 28 |
| `sure`, reason 1 | 38 | `sure`, another answer than with `no` | 178 |
| `sure`, no vote is missing | 135 | `all`, another answer than with `no` | 275 |

Refused, 21 times each: *Size*: 101 votes; one need too many; one need too few. *Need*: a need 0; a need 101. *Vote*: a vote 2; a vote -1.

Two at once, 21 times each: Size before Need, Size before Vote, Need before Vote.

### steps

| Case | Times | Case | Times |
|---|---|---|---|
| the number of figures is 0 | 31 | state 0 with a missing figure, `drop` | 43 |
| the number of figures is 100 | 31 | state 0 though the test holds | 296 |
| the number of steps is 0 | 31 | state 0 after a step that acted | 170 |
| the number of steps is 100 | 52 | `below`, the figure is far below the limit | 126 |
| start is 0 | 381 | `below`, the figure is one below the limit | 83 |
| start is 255 | 114 | `below`, the figure is at the limit | 142 |
| start is M | 149 | `below`, the figure is one above the limit | 59 |
| a figure is -1,000,000,000,000 | 203 | `below`, the figure is far above the limit | 101 |
| a figure is 1,000,000,000,000 | 240 | `most`, the figure is far below the limit | 110 |
| the label is M | 302 | `most`, the figure is one below the limit | 54 |
| the label is start | 839 | `most`, the figure is at the limit | 136 |
| the label is another one | 376 | `most`, the figure is one above the limit | 52 |
| last is 0 | 727 | `most`, the figure is far above the limit | 92 |
| last is an earlier step | 397 | `above`, the figure is far below the limit | 139 |
| last is the last step | 393 | `above`, the figure is one below the limit | 56 |
| last is a step that drops | 153 | `above`, the figure is at the limit | 147 |
| two steps ask the same figure | 749 | `above`, the figure is one above the limit | 66 |
| state 0 | 609 | `above`, the figure is far above the limit | 86 |
| state 1 | 781 | `least`, the figure is far below the limit | 143 |
| state 2 | 670 | `least`, the figure is one below the limit | 53 |
| state 3 | 193 | `least`, the figure is at the limit | 115 |
| state 4 | 153 | `least`, the figure is one above the limit | 45 |
| state 5 | 253 | `least`, the figure is far above the limit | 84 |
| the length of `among` is 1 | 1024 | `equal`, the figure is far below the limit | 130 |
| the length of `among` is 256 | 257 | `equal`, the figure is one below the limit | 68 |
| a label twice in `among` | 535 | `equal`, the figure is at the limit | 176 |
| a limit is -1,000,000,000,000 | 399 | `equal`, the figure is one above the limit | 89 |
| a limit is 1,000,000,000,000 | 424 | `equal`, the figure is far above the limit | 78 |
| `to` is 0 | 582 | the distance is -2,000,000,000,000 | 33 |
| `to` is 255 | 168 | the distance is 2,000,000,000,000 | 24 |
| the place of a figure is 1 | 998 | a step asks a label that an earlier step gave | 389 |
| the place of a figure is 100 | 31 | acted, to the same label | 346 |
| state 5 after a step that drops | 113 | acted, to another label | 464 |
| state 0 with a missing figure, `stay` | 100 |  |  |

Refused, 21 times each: *Size*: 101 figures; 101 steps. *Label*: start -1; start 256. *Figure*: a figure -1,000,000,000,001; a figure 1,000,000,000,001. *Step*: `among` without a label; `among` with 257; a label -1 in `among`; a label 256 in `among`; `to` -1; `to` 256; the place 0; a place beyond the figures; a step and no figure; a limit -1,000,000,000,001; a limit 1,000,000,000,001.

Two at once, 21 times each: Size before Label, Size before Figure, Size before Step, Label before Figure, Label before Step, Figure before Step.

### centre

| Case | Times | Case | Times |
|---|---|---|---|
| the number of dates is 1 | 276 | reason 0 | 928 |
| the number of dates is 1,000 | 60 | reason 1 | 261 |
| the number of centres is 0 | 196 | reason 2 | 391 |
| the number of centres is 1,000 | 40 | reason 2, no centre | 163 |
| the length of `leave` is 0 | 446 | reason 2, all are left out | 127 |
| the length of `leave` is 256 | 69 | reason 2, all others are missing on a date in use | 101 |
| a class twice in `leave` | 257 | a centre is missing on a date that is not in use | 51 |
| `leave` has no class of a centre | 730 | a centre is missing on a date in use, another is not | 204 |
| the class of a centre is 0 | 224 | a centre that is left out is nearer | 53 |
| the class of a centre is 255 | 227 | a tie of one class | 131 |
| a number of the series is -1,000,000 | 202 | a tie of two classes or more | 81 |
| a number of the series is 1,000,000 | 255 | a tie, and the first in the list is not the lowest class | 43 |
| a number of a centre is -1,000,000 | 267 | the place is 1 | 472 |
| a number of a centre is 1,000,000 | 221 | the place is later | 456 |
| least is 1, and n is 1 | 276 | a centre before it in the list is not in use | 219 |
| least is 1 | 346 | D is 0 | 390 |
| least is between | 138 | D is 4,000,000,000,000,000 | 28 |
| least is n | 820 | no next, one centre in use | 341 |
| known dates: none | 89 | no next, several of one class | 281 |
| known dates: some | 413 | the next is as near | 81 |
| known dates: all | 1078 | the next is farther | 225 |
| exactly `least` dates are known | 177 | a tie of two classes for the next | 32 |
| one known date too few | 214 | a second centre of the class is nearer than the next | 60 |

Refused, 21 times each: *Size*: no date; 1,001 dates; 1,001 centres; `leave` with 257. *Class*: a centre of class -1; a centre of class 256; a class -1 in `leave`; a class 256 in `leave`. *Value*: a number -1,000,001 in the series; a number 1,000,001 in the series; a number -1,000,001 in a centre; a number 1,000,001 in a centre. *Least*: least 0; least is n + 1.

Two at once, 21 times each: Size before Class, Size before Value, Size before Least, Class before Value, Class before Least, Value before Least.

### water

| Case | Times | Case | Times |
|---|---|---|---|
| the seasons are 1 1 1 | 69 | the label is 0 | 827 |
| the seasons are 1 1 0 | 69 | the label is 2 | 162 |
| the seasons are 1 1 M | 69 | the label is 3 | 220 |
| the seasons are 1 0 1 | 69 | the label is 4 | 320 |
| the seasons are 1 0 0 | 69 | last is 0 | 403 |
| the seasons are 1 0 M | 69 | last is 1 | 486 |
| the seasons are 1 M 1 | 69 | last is 2 | 220 |
| the seasons are 1 M 0 | 69 | last is 3 | 320 |
| the seasons are 1 M M | 69 | last is 4 | 424 |
| the seasons are 0 1 1 | 69 | step 1, state 1 | 620 |
| the seasons are 0 1 0 | 69 | step 1, state 2 | 621 |
| the seasons are 0 1 M | 69 | step 1, state 3 | 288 |
| the seasons are 0 0 1 | 69 | step 1, state 4 | 324 |
| the seasons are 0 0 0 | 69 | step 2, state 1 | 510 |
| the seasons are 0 0 M | 69 | step 2, state 2 | 510 |
| the seasons are 0 M 1 | 69 | step 2, state 3 | 509 |
| the seasons are 0 M 0 | 69 | step 2, state 5 | 324 |
| the seasons are 0 M M | 68 | step 3, state 1 | 510 |
| the seasons are M 1 1 | 68 | step 3, state 2 | 510 |
| the seasons are M 1 0 | 68 | step 3, state 3 | 509 |
| the seasons are M 1 M | 68 | step 3, state 5 | 324 |
| the seasons are M 0 1 | 68 | step 4, state 0 | 403 |
| the seasons are M 0 0 | 68 | step 4, state 1 | 554 |
| the seasons are M 0 M | 68 | step 4, state 2 | 424 |
| the seasons are M M 1 | 68 | step 4, state 3 | 148 |
| the seasons are M M 0 | 68 | step 4, state 5 | 324 |
| the seasons are M M M | 68 | `drop`, kharif is M | 324 |
| kharif with 2 yes | 421 | `drop`, kharif is 0 | 324 |
| kharif with 3 yes | 476 | `drop`, kharif is 1 | 324 |
| rabi with 1 yes | 585 | `stay`, kharif is M | 288 |
| rabi with 2 yes | 315 | `stay`, kharif is 0 | 296 |
| zaid with 1 yes | 567 | `stay`, kharif is 1 | 297 |
| zaid with 2 yes | 346 | the index is -1,000,000,000,000 | 157 |
| kharif, votes missing, `no` | 63 | the index is 1,000,000,000,000 | 139 |
| kharif, votes missing, `skip` | 342 | the index is 149999, the label before is M | 37 |
| kharif, votes missing, `sure` | 262 | the index is 149999, the label before is 0 | 45 |
| kharif, votes missing, `all` | 200 | the index is 149999, the label before is 2 to 4 | 120 |
| rabi, votes missing, `no` | 76 | the index is 150000, the label before is M | 39 |
| rabi, votes missing, `skip` | 385 | the index is 150000, the label before is 0 | 49 |
| rabi, votes missing, `sure` | 278 | the index is 150000, the label before is 2 to 4 | 153 |
| rabi, votes missing, `all` | 200 | the index is 150001, the label before is M | 45 |
| zaid, votes missing, `no` | 80 | the index is 150001, the label before is 0 | 50 |
| zaid, votes missing, `skip` | 378 | the index is 150001, the label before is 2 to 4 | 131 |
| zaid, votes missing, `sure` | 266 | the index is M, the label before is M | 41 |
| zaid, votes missing, `all` | 201 | the index is M, the label before is 0 | 51 |
| the label is M | 324 | the index is M, the label before is 2 to 4 | 148 |

Refused, 21 times each: *Vote*: a vote -1 in `radar`; a vote 2 in `radar`; a vote -1 in `wet`; a vote 2 in `wet`. *Figure*: index -1,000,000,000,001; index 1,000,000,000,001.

Two at once, 21 times each: Vote before Figure.

### trees

| Case | Times | Case | Times |
|---|---|---|---|
| y is 2,000 | 192 | `bands` all, the years say 1 and 0 | 26 |
| y is 2,199 | 185 | `bands` all, the years say 0 and 0 | 35 |
| last is 2,000 | 302 | `bands` all, the years say M and 1 | 30 |
| last is 2,200 | 273 | `bands` all, the years say M and 0 | 44 |
| from_world is 2,000 | 308 | `bands` all, the years say M and M | 38 |
| from_world is 2,200 | 398 | world is 0 | 203 |
| from_sat is 2,000 | 249 | world is 1 | 300 |
| from_sat is 2,200 | 452 | world is 2 | 102 |
| y is last - 1 | 577 | sat is 5 | 60 |
| y is last | 270 | sat is 6 | 108 |
| y is last + 1 | 222 | sat is 7 | 43 |
| y is from_world - 1 | 427 | sat is 12 | 45 |
| y is from_world | 302 | sat is 13 | 112 |
| y is from_world + 1 | 180 | sat is 14 | 56 |
| y is from_sat - 1 | 444 | there are GLC | 313 |
| y is from_sat | 254 | there are World | 74 |
| y is from_sat + 1 | 186 | there are IndiaSat | 80 |
| glc0 is 0 | 96 | there are GLC and World | 283 |
| glc0 is 255 | 102 | there are GLC and IndiaSat | 185 |
| glc1 is 0 | 94 | there are World and IndiaSat | 133 |
| glc1 is 255 | 90 | there are GLC and World and IndiaSat | 295 |
| world is 0 | 203 | all are out | 175 |
| world is 255 | 188 | GLC is 1 | 415 |
| sat is 0 | 125 | GLC is 0 | 386 |
| sat is 255 | 119 | GLC is M | 275 |
| an entry of `needs` is 1 | 1402 | GLC is out | 462 |
| an entry of `needs` is 3 | 336 | World is 1 | 300 |
| glc0 is 50 | 52 | World is 0 | 298 |
| glc0 is 51 | 112 | World is M | 187 |
| glc0 is 92 | 102 | World is out | 753 |
| glc0 is 93 | 65 | IndiaSat is 1 | 220 |
| glc1 is 50 | 52 | IndiaSat is 0 | 370 |
| glc1 is 51 | 81 | IndiaSat is M | 103 |
| glc1 is 92 | 78 | IndiaSat is out | 845 |
| glc1 is 93 | 44 | `no`, the answer is 1 | 75 |
| years of GLC: 0 | 462 | `no`, the answer is 0 | 264 |
| years of GLC: 1 | 270 | `no`, reason 1 | 47 |
| years of GLC: 2 | 806 | `no`, a vote is missing | 123 |
| glc1 is trees but its year is after `last` | 105 | `skip`, the answer is 1 | 92 |
| `bands` no, the years say 1 and 1 | 31 | `skip`, the answer is 0 | 211 |
| `bands` no, the years say 1 and 0 | 30 | `skip`, reason 1 | 43 |
| `bands` no, the years say 0 and 0 | 35 | `skip`, a vote is missing | 126 |
| `bands` no, the years say M and 1 | 43 | `sure`, the answer is 1 | 83 |
| `bands` no, the years say M and 0 | 30 | `sure`, the answer is 0 | 182 |
| `bands` no, the years say M and M | 28 | `sure`, reason 1 | 45 |
| `bands` skip, the years say 1 and 1 | 28 | `sure`, a vote is missing | 133 |
| `bands` skip, the years say 1 and 0 | 31 | `all`, the answer is 1 | 73 |
| `bands` skip, the years say 0 and 0 | 30 | `all`, the answer is 0 | 149 |
| `bands` skip, the years say M and 1 | 37 | `all`, reason 1 | 40 |
| `bands` skip, the years say M and 0 | 44 | `all`, a vote is missing | 122 |
| `bands` skip, the years say M and M | 33 | `skip`, reason 2 | 38 |
| `bands` sure, the years say 1 and 1 | 26 | `all`, reason 3 | 122 |
| `bands` sure, the years say 1 and 0 | 32 | `sure`, reason 4 | 74 |
| `bands` sure, the years say 0 and 0 | 26 | the need is 1 | 478 |
| `bands` sure, the years say M and 1 | 34 | the need is 2 | 714 |
| `bands` sure, the years say M and 0 | 37 | the need is 3 | 133 |
| `bands` sure, the years say M and M | 50 | the need is above the number of products | 164 |
| `bands` all, the years say 1 and 1 | 28 | the first of `needs` are not the last | 971 |

Refused, 21 times each: *Year*: y 1,999; y 2,200; last 1,999; last 2,201; from_world 1,999; from_world 2,201; from_sat 1,999; from_sat 2,201. *Class*: glc0 -1; glc0 256; glc1 -1; glc1 256; world -1; world 256; sat -1; sat 256; of a product that is out. *Need*: a need 0; a need 4.

Two at once, 21 times each: Year before Class, Year before Need, Class before Need.

Not reached: the cases of `ValueError`, and more than two faults in one question.

## From the images to the label (section 8b)

Three questions begin with the images of a pixel. They have their own files, and use `image_labels.py` for sections 4, 7 and 8.

- `from_images.py`: `answer(question)` for the three questions. The windows, the largest index, the most frequent class and the votes of the months are written there from the words. No code of `reference/images` is used.
- `examples_images.py`: 39 worked examples, of which 1 and 34 are those of the section. 107 checks, all agree.
- `made_up_images.py [SEED [COUNT [KIND]]]`: made-up questions of the kinds `label`, `water` and `trees`, and how often they reach each case. `--write` prints them with their answers, `--large` asks the few with long lists.
- `compare_images.py [SEED [COUNT]]`: the figures and votes against those of `reference/images`, on the made-up questions that are not refused, but for y = 2199. All agree.

`made_up_images.py` has two functions for other programs. `questions(kind, seed, count, answer=None)` gives each question, its answer and the names of its cases. `large(kind, seed, answer=None)` gives the same for lists of 10,000 or 100,000 images, for one image more, and for *Size* in each order with another refusal. The answers come from `answer` when it is given. Both work out each answer a second way, also then, and stop the program at a difference.

### The form

As above, one line of JSON for each question. An image is a list, its time first:

- `scenes`: `[time, share of clouds, QA60, band 3, band 4, band 8]`
- `radar`: `[time, VV]`
- `classes`: `[time, class]`

Each number but the time can be `null`. `cloud` is a member of the first two questions and cannot be `null`. `trees from images` has no scenes and no `cloud`.

```
[{"question": "label from images", "y": 2022, "zone": 0, "cloud": 10000000, "start": 0, "figures": [], "steps": [[[0], 1, "equal", 6, 1, "drop"], [[1], 2, "above", 250000, 0, "stay"], [[1], 3, "above", 500000, 0, "stay"]], "scenes": [[1661990400000, 9999999, 512, null, 1000, 3000], [1661990400000, 0, 1024, null, 0, 1]], "classes": [[1661990400000, 6]]}, {"usual": 6, "wet index": null, "green": 500000, "label": 1, "last": 1, "states": [2, 3, 1], "distances": [0, null, 0]}]
[{"question": "water from images", "y": 2022, "zone": 0, "cloud": 10000000, "gap": "skip", "dry": "stay", "radar": [], "scenes": [], "classes": []}, {"votes": [null, null, null, null, 0, 0, 0, 0, 0, 0, 0, 0], "wet index": null, "label": 0, "last": 0, "states": [3, 1, 1, 0], "distances": [null, -1, -1, null], "seasons": [null, 0, 0]}]
[{"question": "trees from images", "y": 2015, "glc0": 51, "glc1": 0, "sat": 13, "last": 2022, "from_world": 2015, "from_sat": 2017, "needs": [2, 3, 1], "bands": "no", "gap": "all", "zone": 330, "classes": [[1467311399999, 0]]}, {"world": 0, "answer": 0, "reason": 0, "yes": 1, "no": 1, "missing": 0, "need": 3, "products": [1, 0, "out"]}]
[{"question": "water from images", "y": 1969, "zone": 841, "cloud": 10000000, "gap": "no", "dry": "drop", "radar": [], "scenes": [], "classes": []}, {"refused": "Year"}]
```

| `question` | Members of the question | Members of the answer | NAME, in the order of the refusals |
|---|---|---|---|
| `label from images` | `y`, `zone`, `cloud`, `start`, `steps` as in `steps`; `figures`: those from the fourth on; `scenes`, `classes` | `usual`, `wet index`, `green`: a number or `null`; then as `steps` | `Size`, `Label`, `Figure`, `Step`, `Year`, `Zone`, `Size` (of a list of images), `Time`, `Value`, `Class` |
| `water from images` | `y`, `zone`, `cloud`, `gap`, `dry`, `radar`, `scenes`, `classes` | `votes`: the 12 from July to June, each 1, 0 or `null`; `wet index`; then as `water` | `Year`, `Zone`, `Size`, `Time`, `Value`, `Class` |
| `trees from images` | those of `trees` without `world`; `zone`, `classes` | `world`: a class or `null`; then as `trees` | `Year`, `Class`, `Need`, `Zone`, `Size`, `Time`, `Class` (of an image) |

The place of a figure in a step counts the three of the images: 1 is `usual`, 2 `wet index`, 3 `green`, 4 the first of `figures`. An image with another number of entries, and a word that is no choice, stop the program with `ValueError`.

### Where the words were wrong

These two points and the first two open ones below have been written into the rule since, as they were read here.

1. **The year before 2017.** "That [...] a year before 2017 is given the images of the year from July 2017 are not looked at here." The windows are made from y, so these images lie in no window of an earlier y. Smallest case: y = 2016 and one image of class 6 on 1 September 2017. `usual` is `M`, and not 6. Read: as it is computed. In its place: "For a year before 2017 the caller asks with y = 2017 to get what the code does."
2. **The year from July 2199.** Section 8b takes y up to 2199 and leaves the windows to rule_1.md, which refuses each window that ends after 31 December 2199. Smallest case: y = 2199 and no image. By rule_1.md this is *Window*, a refusal that section 8b does not have. Read: the question is accepted, and the windows go on to 30 June 2200 (1 July 2200 for trees), in a year without 29 February. To add: "The windows of y = 2199 end in 2200, after the last day of rule_1.md, and are used all the same."

### Where the words leave something open

1. **Scenes without an index.** Section 6 asks for `largest` and does not give its `no_image` and `no_value`, which can be `zero`, as in entries 167 and 168. For no image, `M` is said below the table. For images in the window without an index it is not. Smallest case: one scene in the year with all bands `M`. `green` is `M` or 0, and with 0 the second step of 87 acts. Read: `M`. To add to section 6: "`no_image` and `no_value` are `none`, there is no limit, and the scale is 1."
2. **`world` when World is out.** Smallest case: y = 2014, `from_world` = 2015, one image of class 1 in the year. Read: `world` in the answer is 1, and the vote is *out*. To add: "`world` is given also when World is out."

3. **Clouds in section 6.** The table there still says "with less than 10% clouds", and does not name `QA60`. Section 8b has a setting `cloud` and refers to that table. Smallest case: `cloud` = 20,000,000 and one scene of 15%. By the table `green` is `M`, by "Clouds" it is a number. Read: "Clouds" holds. To write in the table: "with a share of clouds below `cloud` (section 8b)", and below it: "So they are `M` when no scene that counts has both bands at a clear pixel."
4. **"Add no rule of their own"**, in the first lines of section 8b, is not so since "Clouds" stands there. To add: "but for the clouds".
5. **The refusals "for all three".** `cloud`, a share and `QA60` are not in `trees from images`. Read: they are looked at where the question has them. Nothing to change.
6. **Two ways to be left out give one answer.** A scene that does not count and a scene that is not clear both give no index, and no answer of section 8b says how many scenes there were. So no question can tell a program that mixes them up from one that does not. This is no fault.

### What the made-up questions reach

`label` has 312 cases, `water` 638 and `trees` 217. In 2,000 questions of a kind each occurs at least 20 times for the seeds 1 to 25. 2,000 questions take 1.5 seconds for `label`, 2 for `water` and 0.2 for `trees`, and have 33, 29 and 0.7 MB of text. `made_up_images.py 1` prints all numbers. The groups are:

- *Windows.* An image at the last moment before, the first, the last and the first moment after each window, for the zones 0, 330, -720, 840 and others. "Decides" means that the figure or vote is another one when this image changes sides. 30 June of y and of y + 1, the last day of each month, 28 and 29 February in years with and without a leap day, 2100 and 2200.
- *Figures.* Ties, with and without water. No image, images outside only, and images without a number, for each month and figure. Both bands 0, a band below 0, a half before rounding.
- *Labels.* Each state of each step of 87 to 90 and 92, with a figure one below, at and one above each limit but those of `equal`. Made-up steps with 0 to 100 steps and 3 to 100 figures. The 27 seasons, each label, state and `gap` of water. The products and answers of trees.
- *Clouds.* "Decides" means that a figure is another one without the scene, or with it as it would be seen: a share one below, at and one above `cloud`, and a missing one; bit 10 without bit 11, 11 without 10, both, and a missing `QA60`; 9 or 12 as the only bit of a scene that is seen; `cloud` 0 with a scene of 0%; `cloud` 10^8 with a scene of 10% or more, and with one of 100%; the largest index in a scene that does not count. `cloud`, a share and `QA60` at both sides of their ranges are refused, a share with a clear and an unclear `QA60`, and `QA60` in a scene that counts and in one that does not.
- *Refusals.* Each fault, each order of two (in `label` and `water` a question can have a third fault behind them), each with all other lists empty and not empty, with each `gap`, `dry` and `bands`, and *Value* and *Class* of an image in a window and outside every window. The faults of a step are drawn and not counted one by one.

Not reached: the cases of `ValueError`, and more than three faults on purpose. An order of two refusals with one name (*Size* and *Size*, *Class* and *Class*, *Year* and *Year*) cannot be seen in an answer. *Size* of a list of 100,001 images is in `large` only, and so are all orders with *Size* in `trees`.
