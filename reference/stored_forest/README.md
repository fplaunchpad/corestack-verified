# A plain program for evapotranspiration from stored trees

It follows the words of `experiments/coverage/images/rule_8.md`, sections 0, 1 and 3, and nothing else. It is a test for other programs: it is not verification and proves nothing. Only the standard library of Python is used.
Run in this folder with `../../.tools/venv/bin/python`.

- `stored_forest.py`: the rule. `answer(question)` takes any question.
- `examples.py`: the worked examples 12 to 20, and two more tables that are no tree. 26 checks, all agree.
- `made_up.py [SEED [COUNT]]`: made-up questions, and in how many each case occurs. It ends with an error when a case is too seldom, or when an answer is not the one it works out itself. 2,000 questions take about 2 seconds.
- `made_up.py SEED COUNT --write`: the same questions with their answers as text, in the form below. 2,000 are 38 MB, most of it 21 trees with 100,001 nodes, which are to be refused.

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

In 2,000 questions with seed 1, of which 861 are refused. The number is that of the questions with the case. Each case occurs in at least 20 questions for the seeds 1 to 10, and both programs agree on all of these questions.

| Case | Questions |
|---|---|
| reason 5, and no tree asks for what is missing | 54 |
| the root is not whole, and nearer than 10^-12 to the limit, feature 0 is above it | 47 |
| the root is not whole, and nearer than 10^-12 to the limit, feature 0 is below it | 44 |
| a is 1 | 616 |
| a is 1,000,000,000 | 123 |
| b is 1 | 274 |
| b is 1,000,000,000 | 306 |
| the time is -100,000,000,000,000 | 39 |
| the time is 100,000,000,000,000 | 50 |
| a zone is 1 | 120 |
| a zone is 100 | 141 |
| a band is 0 | 449 |
| a band is 65,535 | 219 |
| a place is -1,000,000,000,000 | 115 |
| a place is 1,000,000,000,000 | 115 |
| no weather image | 66 |
| 20 zones | 40 |
| no forest at all | 43 |
| 20 forests | 40 |
| reason 0 | 395 |
| reason 1 | 164 |
| reason 2 | 124 |
| reason 3 | 75 |
| reason 4 | 171 |
| reason 5 | 210 |
| reasons 1 and 3 both hold | 93 |
| reasons 1 and 4 both hold | 41 |
| reasons 1 and 5 both hold | 40 |
| reasons 2 and 3 both hold | 96 |
| reasons 2 and 4 both hold | 35 |
| reasons 2 and 5 both hold | 37 |
| reasons 3 and 4 both hold | 79 |
| reasons 3 and 5 both hold | 56 |
| reason 2, and a later zone has a forest | 40 |
| a weather image 12 h and 1 ms before | 105 |
| a weather image 12 h before | 175 |
| a weather image at the time | 269 |
| a weather image 12 h less 1 ms after | 145 |
| a weather image 12 h after | 109 |
| one weather image in the 24 hours | 390 |
| two or more weather images in the 24 hours | 215 |
| images, but none in the 24 hours | 124 |
| none in the 24 hours, with one 12 h and 1 ms before | 57 |
| none in the 24 hours, with one 12 h after | 63 |
| the pixel is inside | 126 |
| the pixel is on the left edge | 81 |
| the pixel is on the right edge | 75 |
| the pixel is on the lower edge | 71 |
| the pixel is on the upper edge | 71 |
| the pixel is on a centre, lower left | 46 |
| the pixel is on a centre, lower right | 49 |
| the pixel is on a centre, upper left | 42 |
| the pixel is on a centre, upper right | 44 |
| the lower left cell has no number, `none` | 41 |
| the lower right cell has no number, `none` | 45 |
| the upper left cell has no number, `none` | 42 |
| the upper right cell has no number, `none` | 34 |
| the lower left cell has no number, `leave`, and a tree asks for the quantity | 36 |
| the lower right cell has no number, `leave`, and a tree asks for the quantity | 40 |
| the upper left cell has no number, `leave`, and a tree asks for the quantity | 30 |
| the upper right cell has no number, `leave`, and a tree asks for the quantity | 30 |
| a cell without a number has the weight 0, and a tree asks for the quantity | 152 |
| no cell that counts has a number, `leave` | 49 |
| no cell that counts has a number, `leave`, and one with the weight 0 has | 45 |
| a cell has a number in some images and not in others, and a tree asks for the quantity | 49 |
| the answer is above 0 | 170 |
| the answer is below 0 | 171 |
| the answer is 0 | 54 |
| an exact half above 0 | 56 |
| an exact half below 0 | 61 |
| the second zone has a forest too | 113 |
| the forest of the first zone is not the first forest | 218 |
| trees: 1 | 89 |
| trees: 2 | 92 |
| trees: 3 to 20 | 172 |
| trees: 100 or more | 42 |
| a tree of one leaf | 131 |
| a way of five splits or more | 299 |
| the second node of a split has the smaller number | 346 |
| the way goes to a node that is not the next one | 385 |
| a leaf is -1,000,000,000,000 | 229 |
| a leaf is 1,000,000,000,000 | 184 |
| a limit is -1,000,000,000,000,000,000 | 140 |
| a limit is 1,000,000,000,000,000,000 | 124 |
| feature 1 is 0 : 0 | 49 |
| feature 2 is 0 : 0 | 50 |
| feature 3 is 0 : 0 | 43 |
| feature 5 is 0 : 0 | 42 |
| feature 6 is 0 : 0 | 52 |
| 0 : 0 with a limit of 0, 1 or -1 billionths | 79 |
| the root is whole | 85 |
| the root is not whole | 190 |
| the root is not whole, and the limit is within a billionth | 140 |
| feature 0: s is above 0 | 257 |
| feature 0: s is 0 or below | 34 |
| feature 0: s is below 0, and its square is larger than the number below the root | 31 |

A split on the way of the pixel, with the feature at its limit or beside it:

| Feature | At its limit | Above it by a billionth or less | Below it by a billionth or less |
|---|---|---|---|
| 0 | 83 | 79 | 68 |
| 1 | 57 | 99 | 69 |
| 2 | 46 | 87 | 74 |
| 3 | 38 | 89 | 59 |
| 4 | 57 | 94 | 82 |
| 5 | 52 | 98 | 73 |
| 6 | 49 | 91 | 74 |
| 7 | 60 | 62 | 59 |
| 8 | 99 | 64 | 68 |
| 9 | 61 | 72 | 68 |
| 10 | 77 | 57 | 69 |
| 11 | 67 | 75 | 64 |
| 12 | 75 | 75 | 57 |
| 13 | 81 | 77 | 52 |
| 14 | 64 | 84 | 59 |
| 15 | 78 | 69 | 54 |
| 16 | 72 | 69 | 61 |
| 17 | 75 | 68 | 56 |
| 18 | 75 | 69 | 69 |
| 19 | 78 | 69 | 64 |
| 20 | 82 | 71 | 68 |
| 21 | 73 | 73 | 62 |
| 22 | 61 | 64 | 57 |
| 23 | 63 | 68 | 71 |
| 24 | 76 | 58 | 72 |
| 25 | 69 | 72 | 61 |

Refused, each 21 times or more: Tree: a loop: a split leads to a node before it; Place: x1 > x2 or y1 > y2; Tree: 100,001 nodes; Tree: a leaf is out of range; Tree: a tree without a node; Tree: a wrong tree in a forest that is not the model; Place before Zone; Place: x1 = x2 or y1 = y2; Zone: a zone twice; Time: the time of the pixel is out of range; Time: two weather images have one time; Scene before Time; Scene: a band is -1; Zone: the zone of a forest is 0 or 101; Place: the pixel is left or right of the centres; Tree: two splits name one node; Tree: a split leads to a node below 0; Tree: a part that is cut off and is a loop; Time before Weather; Time: the time of a weather image is out of range; Tree: a split leads to a node that does not exist; Scale: b is 0 or 1,000,000,001; Tree: 1,001 trees; Size: 101 weather images; Zone: two forests of one zone; Size before Scene; Size: 21 zones; Tree before Scale; Tree: no tree; Scale: a is 0 or 1,000,000,001; Time: a weather image is before the one before it; Weather before Place; Weather: the same in an image outside the 24 hours; Zone: a zone is 0 or 101; Place: the pixel is below or above the centres; Place: a centre is out of range; Scene: a band is 65,536; Size: 21 forests; Tree: one split names a node twice, and nobody names another one; Weather: a number is -1,000,000,000,000,000,001 or 1,000,000,000,000,000,001; Tree: feature 26 or -1; Tree: a leaf that nobody names; Tree: one split names a node twice; Zone before Tree; Tree: two splits name one node, and nobody names another one; Tree: a limit is out of range; Tree: a split leads to itself; Tree: a part that is cut off and whole in itself.

**Planted faults.** 93 wrong copies of `stored_forest.py` were asked the 2,000 questions of seed 1. All were found. The fewest: feature -1 is taken 5; each tree rounded 8; a split may lead to itself 10; only the first node is looked at 10; only the second node is looked at 11; mean over time with the missing as 0 15; x1 = x2 is taken 15. Two names of a refusal exchanged: 21 each. Copies that take a table that is no tree: no look at the names 126; a node may be named twice by one split 21; two splits may name one node 21; a node may be named twice 42; nobody has to name a node 42; nobody has to name a leaf 21; a part that is cut off is taken 21; only the number of the names is counted 42; only one split more leaves than splits is asked 42; only that all are reached from node 0 42; a split may lead to itself 10; to a node before it 21.

**Not tested.** `ValueError`. Two names of a refusal at once that are not neighbours in their order.
