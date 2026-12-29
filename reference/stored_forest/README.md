# A plain program for evapotranspiration from stored trees

It follows the words of `experiments/coverage/images/rule_8.md`, sections 0, 1 and 3, and nothing else. It is a test for other programs: it is not verification and proves nothing. Only the standard library of Python is used.
Run in this folder with `../../.tools/venv/bin/python`.

- `stored_forest.py`: the rule. `answer(question)` takes any question.
- `examples.py`: the worked examples 12 to 20, and two more tables that are no tree. 27 checks, all agree.
- `made_up.py [SEED [COUNT]]`: made-up questions, and in how many each case occurs. It ends with an error when a case is too seldom, or when an answer is not the one it works out itself. 2,000 questions take about 2 seconds.
- `made_up.py SEED COUNT --write`: the same questions with their answers as text, in the form below. 2,000 are 44 MB, most of it 21 trees with 100,001 nodes, which are to be refused.

**For a comparison.** `made_up.made(seed, count)` gives `(question, cases, answer)`, all from `made_up.py` alone. `made_up.questions(seed, count, answer)` gives `(question, answer(question), cases)` for any function `answer`, and compares nothing. `made_up.large(seed)` gives `(name, question, answer)` for four large forests: up to 1,000 trees, 99,999 nodes, a way of 49,999 splits, and 100 weather images.

## The form of a question and of an answer

One line of JSON for each question: a list of two objects, the question and its answer. Every number is a whole number without a point or an exponent. Missing (`M`) is `null`. The members of an object are found by their names. Their order says nothing. The order of a list does.

```
[{"question": "forest", "pixel": [1000, 1000, 2000, 1000, 3000, 2000, 1000, 40000], "time": 0, "images": [[0, [[0, 0, 0, 0], ... 17 of these]]], "place": [0, 4, 0, 4, 2, 2], "zones": [7], "forests": [[7, [[[2, 500000000, 1, 2], [30000000], [50000000]]]]], "short": "none", "a": 1, "b": 10000}, {"answer": [3000, 0, 7]}]
[{"question": "forest", ... , "b": 0}, {"refused": "Scale"}]
```

- `pixel`: B1 to B7 and T, each a number or `null`. `time`: the time of the image, in milliseconds.
- `images`: the weather images. Each is `[time, quantities]`, and `quantities` has 17 lists of four, for the features 9 to 25. The four are lower left, lower right, upper left, upper right, each a number of billionths or `null`.
- `place`: `[x1, x2, y1, y2, x, y]`.
- `zones`: a list of numbers. `forests`: a list of `[zone, trees]`. A tree is a list of nodes, and the place in the list is the number of the node, from 0. A leaf is `[number]`, in millionths. A split is `[feature, limit, first, second]`, with the limit in billionths.
- `short`: `"none"` or `"leave"`. `a`, `b`: numbers.
- The answer: `{"answer": [number, reason, zone]}`. The number is `null` when the reason is not 0, and the zone is `null` with reason 1.
- A question that is refused has the answer `{"refused": NAME}` and nothing else. NAME is `Size`, `Scene`, `Time`, `Weather`, `Place`, `Zone`, `Tree` or `Scale`.

## Two ways

| | `stored_forest.py` | `made_up.py` |
|---|---|---|
| features 1 to 25 | exact fractions | decimal numbers of 120 digits. Two numbers nearer than 10^-60 are equal: different ones cannot be so near |
| feature 0 | s and s², without a root | the root by its digits |
| the weather | the mean over time, then the sum with four weights | the same mean, then along x and along y. With a missing cell the parts of the area opposite to each cell |
| a tree | from node 0 down | the leaf from which the way back leads to node 0. It stops with an error when there is not exactly one |
| the rounding | whole numbers | decimal numbers |

Both programs have one author, so a wrong reading of the words would be in both.

## The words

**Tables that are no tree.** Every node but node 0 has to be named by exactly one split, and once, and each split names larger numbers than its own. All else is refused as `Tree`. Both parts are needed. A part that is cut off and is a loop has each of its nodes named once, and only the order of the numbers shows it. A tree has an odd number of nodes, so the largest that is taken has 99,999.

**Other words**, as they are read:

- The zone of a forest has no range of its own. Read as that of the zones, 1 to 100. One out of range, and two forests of one zone, are refused as `Zone`, not `Tree`.
- *Size* names weather images, zones and forests. So a wrong number of trees or nodes is `Tree`.
- A split that names a node that does not exist is `Tree`.
- An image in the 24 hours with no number at all gives reason 5, not 4.
- With `none` too, a cell with the weight 0 may be missing.

## What the made-up questions reach

In 2,000 questions with seed 1, of which 924 are refused. The number is that of the questions with the case. Each case occurs in at least 20 questions for the seeds 1 to 10, and both programs agree on all of these questions.

| Case | Questions |
|---|---|
| reason 5, and no tree asks for what is missing | 35 |
| the root is not whole, and nearer than 10^-12 to the limit, feature 0 is above it | 46 |
| the root is not whole, and nearer than 10^-12 to the limit, feature 0 is below it | 40 |
| a is 1 | 557 |
| a is 1,000,000,000 | 122 |
| b is 1 | 276 |
| b is 1,000,000,000 | 284 |
| the time is -100,000,000,000,000 | 58 |
| the time is 100,000,000,000,000 | 51 |
| a zone is 1 | 127 |
| a zone is 100 | 135 |
| a band is 0 | 430 |
| a band is 65,535 | 216 |
| a place is -1,000,000,000,000 | 108 |
| a place is 1,000,000,000,000 | 108 |
| no weather image | 76 |
| 20 zones | 37 |
| no forest at all | 34 |
| 20 forests | 53 |
| reason 0 | 404 |
| reason 1 | 127 |
| reason 2 | 94 |
| reason 3 | 78 |
| reason 4 | 195 |
| reason 5 | 178 |
| reasons 1 and 3 both hold | 76 |
| reasons 1 and 4 both hold | 33 |
| reasons 1 and 5 both hold | 29 |
| reasons 2 and 3 both hold | 79 |
| reasons 2 and 4 both hold | 29 |
| reasons 2 and 5 both hold | 27 |
| reasons 3 and 4 both hold | 66 |
| reasons 3 and 5 both hold | 56 |
| reason 2, and a later zone has a forest | 36 |
| a weather image 12 h and 1 ms before | 109 |
| a weather image 12 h before | 166 |
| a weather image at the time | 269 |
| a weather image 12 h less 1 ms after | 140 |
| a weather image 12 h after | 111 |
| one weather image in the 24 hours | 385 |
| two or more weather images in the 24 hours | 197 |
| images, but none in the 24 hours | 138 |
| none in the 24 hours, with one 12 h and 1 ms before | 65 |
| none in the 24 hours, with one 12 h after | 72 |
| the pixel is inside | 128 |
| the pixel is on the left edge | 67 |
| the pixel is on the right edge | 82 |
| the pixel is on the lower edge | 74 |
| the pixel is on the upper edge | 71 |
| the pixel is on a centre, lower left | 39 |
| the pixel is on a centre, lower right | 43 |
| the pixel is on a centre, upper left | 44 |
| the pixel is on a centre, upper right | 34 |
| the lower left cell has no number, `none` | 37 |
| the lower right cell has no number, `none` | 41 |
| the upper left cell has no number, `none` | 38 |
| the upper right cell has no number, `none` | 38 |
| the lower left cell has no number, `leave`, and a tree asks for the quantity | 24 |
| the lower right cell has no number, `leave`, and a tree asks for the quantity | 29 |
| the upper left cell has no number, `leave`, and a tree asks for the quantity | 39 |
| the upper right cell has no number, `leave`, and a tree asks for the quantity | 35 |
| a cell without a number has the weight 0, and a tree asks for the quantity | 146 |
| no cell that counts has a number, `leave` | 29 |
| no cell that counts has a number, `leave`, and one with the weight 0 has | 37 |
| a cell has a number in some images and not in others, and a tree asks for the quantity | 47 |
| the answer is above 0 | 313 |
| the answer is 0 | 91 |
| an exact half | 128 |
| the second zone has a forest too | 132 |
| the forest of the first zone is not the first forest | 212 |
| trees: 1 | 87 |
| trees: 2 | 77 |
| trees: 3 to 20 | 197 |
| trees: 100 or more | 43 |
| a tree of one leaf | 136 |
| a way of five splits or more | 324 |
| the second node of a split has the smaller number | 349 |
| the way goes to a node that is not the next one | 392 |
| a leaf is 0 | 337 |
| a leaf is 1,000,000,000 | 224 |
| a limit is -1,000,000,000,000,000,000 | 121 |
| a limit is 1,000,000,000,000,000,000 | 156 |
| feature 1 is 0 : 0 | 45 |
| feature 2 is 0 : 0 | 39 |
| feature 3 is 0 : 0 | 41 |
| feature 5 is 0 : 0 | 49 |
| feature 6 is 0 : 0 | 39 |
| 0 : 0 with a limit of 0, 1 or -1 billionths | 74 |
| the root is whole | 73 |
| the root is not whole | 217 |
| the root is not whole, and the limit is within a billionth | 153 |
| feature 0: s is above 0 | 259 |
| feature 0: s is 0 or below | 44 |
| feature 0: s is below 0, and its square is larger than the number below the root | 42 |

A split on the way of the pixel, with the feature at its limit or beside it:

| Feature | At its limit | Above it by a billionth or less | Below it by a billionth or less |
|---|---|---|---|
| 0 | 69 | 83 | 79 |
| 1 | 52 | 119 | 78 |
| 2 | 47 | 105 | 75 |
| 3 | 45 | 101 | 63 |
| 4 | 59 | 105 | 84 |
| 5 | 44 | 98 | 73 |
| 6 | 45 | 99 | 80 |
| 7 | 80 | 57 | 58 |
| 8 | 99 | 69 | 65 |
| 9 | 73 | 67 | 72 |
| 10 | 83 | 74 | 68 |
| 11 | 71 | 76 | 63 |
| 12 | 73 | 75 | 59 |
| 13 | 84 | 75 | 78 |
| 14 | 71 | 87 | 81 |
| 15 | 75 | 75 | 52 |
| 16 | 74 | 63 | 65 |
| 17 | 75 | 80 | 66 |
| 18 | 95 | 66 | 72 |
| 19 | 71 | 89 | 60 |
| 20 | 67 | 62 | 63 |
| 21 | 60 | 74 | 72 |
| 22 | 66 | 76 | 72 |
| 23 | 68 | 83 | 63 |
| 24 | 66 | 72 | 64 |
| 25 | 77 | 87 | 64 |

Refused, each 21 times or more: Tree: no tree; Place: x1 > x2 or y1 > y2; Tree: 100,001 nodes; Tree before Scale; Tree: a split leads to itself; Zone before Tree; Zone: the zone of a forest is 0 or 101; Tree: a leaf is -1; Tree: feature 26; Size: 21 zones; Time before Weather; Time: two weather images have one time; Place: a centre is out of range; Tree: feature -1; Tree: one split names a node twice; Weather before Place; Weather: the same in an image outside the 24 hours; Tree: a leaf that nobody names; Tree: a tree without a node; Tree: a split leads to a node below 0; Size: 101 weather images; Scene: a band is 65,536; Time: a weather image is before the one before it; Tree: a limit is out of range; Tree: 1,001 trees; Place: y1 = y2; Tree: one split names a node twice, and nobody names another one; Size: 21 forests; Tree: a part that is cut off and is a loop; Weather: a number is -1,000,000,000,000,000,001 or 1,000,000,000,000,000,001; Place: the pixel is left or right of the centres; Scale: a is 0 or 1,000,000,001; Place before Zone; Place: the pixel is below or above the centres; Tree: a part that is cut off and whole in itself; Zone: two forests of one zone; Size before Scene; Tree: a loop: a split leads to a node before it; Tree: a wrong tree in a forest that is not the model; Scene: a band is -1; Tree: two splits name one node; Tree: a split leads to a node that does not exist; Time: the time of the pixel is out of range; Tree: two splits name one node, and nobody names another one; Scale: b is 0 or 1,000,000,001; Time: the time of a weather image is out of range; Zone: a zone is 0 or 101; Place: x1 = x2; Zone: a zone twice; Scene before Time; Tree: a leaf is 1,000,000,001.

**Two faults at once.** For each two names that are neighbours in the order, each of these faults of the one is put beside each of the other: 184 pairs, each once or more with every seed. In each of these questions both faults are there: without the checks of the first name the answer is the second one.

**Planted faults.** 136 wrong copies of `stored_forest.py` were asked the 2,000 questions of seed 1. All were found. The fewest, but for the order of the refusals: each tree rounded 5; only the first node is looked at 10; only the second node is looked at 11; a split may lead to itself 14; mean over time with the missing as 0 15.

- *Leaves*: a leaf of -1 is taken 21; a leaf of 0 is refused 859; a leaf of 10^9 is refused 550; a leaf of 10^9 + 1 is taken 21; a leaf up to 10^12 is taken, also below 0 42.
- *Tables that are no tree*: no look at the names 126; a node may be named twice by one split 21; two splits may name one node 21; a node may be named twice 42; nobody has to name a node 42; nobody has to name a leaf 21; a part that is cut off is taken 21; only the number of the names is counted 42; only one split more leaves than splits is asked 42; only that all are reached from node 0 42; a split may lead to itself 14; to a node before it 21.
- *The order*: two neighbouring names exchanged, at least 21 each. In 39 copies only one part of the checks of a name has another place, such as the leaves after *Scale* or the forests of one zone before *Place*: from 2 to 43.

**Not tested.** `ValueError`. Two names of a refusal at once that are not neighbours in their order.
