# A plain program for evapotranspiration from stored trees

It follows the words of `experiments/coverage/images/rule_8.md`, sections 0, 1 and 3 with *The trees as text*, and nothing else. It is a test for other programs: it is not verification and proves nothing. Only the standard library of Python is used.
Run in this folder with `../../.tools/venv/bin/python`.

- `stored_forest.py`: the rule. `answer(question)` takes any question.
- `examples.py`: the worked examples 12 to 20, two more tables that are no tree, and texts of trees, which have no example in the rule. 43 checks, all agree.
- `made_up.py [SEED [COUNT [KIND]]]`: made-up questions, and in how many each case occurs. KIND is `list` (default), with trees as lists of nodes, or `text`, with most of them as texts. It ends with an error when a case is too seldom, or when an answer is not the one it works out itself. 2,000 questions take a few seconds.
- `made_up.py SEED COUNT KIND --write`: the same questions with their answers as text, in the form below. 2,000 of `list` are 44 MB, most of it 21 trees with 100,001 nodes, which are to be refused. 2,000 of `text` are 9 MB.

**For a comparison.** `made_up.made(seed, count, kind, names)` gives `(question, cases, answer)`, all from `made_up.py` alone. `made_up.questions(seed, count, answer, kind, names)` gives `(question, answer(question), cases)` for any function `answer`, and compares nothing. `made_up.large(seed, names)` gives `(name, question, answer)` for eight large forests: up to 1,000 trees, 99,999 nodes, a way of 49,999 splits, 100 weather images, and texts of up to 100,001 lines. `made_up.open_questions(names)` gives `(what, question, answer)` for the texts on which the words have two readings, see *The words*. Leave out `names` for those of this folder, or **give the 26 true names**: a program that has the names built in needs that.

## The form of a question and of an answer

One line of JSON for each question: a list of two objects, the question and its answer. Every number is a whole number without a point or an exponent. Missing (`M`) is `null`. The members of an object are found by their names. Their order says nothing. The order of a list does.

```
[{"question": "forest", "pixel": [1000, 1000, 2000, 1000, 3000, 2000, 1000, 40000], "time": 0, "images": [[0, [[0, 0, 0, 0], ... 17 of these]]], "place": [0, 4, 0, 4, 2, 2], "zones": [7], "forests": [[7, [[[2, 500000000, 1, 2], [30000000], [50000000]]]]], "short": "none", "a": 1, "b": 10000}, {"answer": [3000, 0, 7]}]
[{"question": "forest", ... , "b": 0}, {"refused": "Scale"}]
```

- `pixel`: B1 to B7 and T, each a number or `null`. `time`: the time of the image, in milliseconds.
- `images`: the weather images. Each is `[time, quantities]`, and `quantities` has 17 lists of four, for the features 9 to 25. The four are lower left, lower right, upper left, upper right, each a number of billionths or `null`.
- `place`: `[x1, x2, y1, y2, x, y]`.
- `zones`: a list of numbers. `forests`: a list of `[zone, trees]`. A tree is a list of nodes, and the place in the list is the number of the node, from 0. A leaf is `[number]`, in millionths. A split is `[feature, limit, first, second]`, with the limit in billionths. In place of the list a tree can be a string, see below.
- **A tree as text** stands in the place of its list of nodes, as one string with all its lines and a newline (`\n` in JSON) at the end of each: `"1) root 9 8.5 7 (12)\n  2) n2 <= 0.5 4 0 30.0 *\n  3) n2 > 0.5 5 0 50.0 *\n"`. Nothing is taken off or added. One forest can have texts and lists. The strings of the made-up questions have only ASCII characters, with a tab and a return in some.
- `names`: the names of the features 0 to 25, in this order, 26 different strings. It is there in all questions of kind `text`, and in no other. The words speak of "the 26 names" and do not list them, so the question gives them.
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
| a text | read line by line from the first, with the lines that have to come kept waiting | made from a tree that is known. A text with a change by chance is taken apart into words by the number of its node and written again, and has to come out as it was |

Both programs have one author, so a wrong reading of the words would be in both.

## The words

**Tables that are no tree.** Every node but node 0 has to be named by exactly one split, and once, and each split names larger numbers than its own. All else is refused as `Tree`. Both parts are needed. A part that is cut off and is a loop has each of its nodes named once, and only the order of the numbers shows it. A tree has an odd number of nodes, so the largest that is taken has 99,999.

**Other words**, as they are read:

- The zone of a forest has no range of its own. Read as that of the zones, 1 to 100. One out of range, and two forests of one zone, are refused as `Zone`, not `Tree`.
- *Size* names weather images, zones and forests. So a wrong number of trees or nodes is `Tree`.
- A split that names a node that does not exist is `Tree`.
- An image in the 24 hours with no number at all gives reason 5, not 4.
- With `none` too, a cell with the weight 0 may be missing.

**The trees as text.** Where the words can be read in two ways, or leave something out, with the reading taken. The first four are in `open_questions` and in no other made-up question, so that they do not disturb a comparison.

1. *A used number without a point*, such as a limit of `1`. "At least one digit on each side of the point" can ask for a point, or speak only of numbers that have one. Taken: `1` is a number.
2. *A number that is not used, with a point at its begin or end*: `.5`, `5.`. "A number of digits with at most one point" does not say where the point stands. Taken: anywhere, with at least one digit. A point alone is refused.
3. *Too many digits that are zeros*: a limit of `0.5000000000`. "At most 9 digits after the point" refuses it. "A number that would need more digits" would not. Taken: refused.
4. *The same LIMIT*: `0.5` in one child and `0.50` in the other. The same number, but not the same word. Taken: refused, as a LIMIT is a piece of the text.
5. *The names* are not listed. See `names` above.
6. *Zeros at the begin of a number and a minus before 0*: `007.0`, `-0.0`. Only the number of the node is said to have no leading zeros. Taken: allowed, and -0.0 is 0. These are in the made-up questions, with cases of their own.
7. *Lists beside texts*: "each tree" can mean all trees of a question. Taken: each tree by itself is one or the other.
8. *The limits of a list* hold for a text too: 1 to 100,000 lines, limits up to 10^9 and leaves up to 1,000 in the units of the text. All else is `Tree`, at its place in the order of the refusals: after `Zone`, before `Scale`.
9. *A digit* is one of 0 to 9.

## What the made-up questions reach

*With trees as lists.* In 2,000 questions with seed 1, of which 924 are refused. The number is that of the questions with the case. Each case occurs in at least 20 questions for the seeds 1 to 10, and both programs agree on all of these questions.

| Case | Questions |
|---|---|
| reason 5, and no tree asks for what is missing | 33 |
| the root is not whole, and nearer than 10^-12 to the limit, feature 0 is above it | 41 |
| the root is not whole, and nearer than 10^-12 to the limit, feature 0 is below it | 42 |
| a is 1 | 592 |
| a is 1,000,000,000 | 115 |
| b is 1 | 263 |
| b is 1,000,000,000 | 286 |
| the time is -100,000,000,000,000 | 58 |
| the time is 100,000,000,000,000 | 51 |
| a zone is 1 | 135 |
| a zone is 100 | 132 |
| a band is 0 | 439 |
| a band is 65,535 | 219 |
| a place is -1,000,000,000,000 | 108 |
| a place is 1,000,000,000,000 | 109 |
| no weather image | 76 |
| 20 zones | 33 |
| no forest at all | 68 |
| 20 forests | 50 |
| reason 0 | 398 |
| reason 1 | 112 |
| reason 2 | 143 |
| reason 3 | 59 |
| reason 4 | 189 |
| reason 5 | 175 |
| reasons 1 and 3 both hold | 46 |
| reasons 1 and 4 both hold | 32 |
| reasons 1 and 5 both hold | 22 |
| reasons 2 and 3 both hold | 90 |
| reasons 2 and 4 both hold | 44 |
| reasons 2 and 5 both hold | 39 |
| reasons 3 and 4 both hold | 47 |
| reasons 3 and 5 both hold | 48 |
| reason 2, and a later zone has a forest | 45 |
| a weather image 12 h and 1 ms before | 108 |
| a weather image 12 h before | 162 |
| a weather image at the time | 256 |
| a weather image 12 h less 1 ms after | 146 |
| a weather image 12 h after | 112 |
| one weather image in the 24 hours | 377 |
| two or more weather images in the 24 hours | 196 |
| images, but none in the 24 hours | 136 |
| none in the 24 hours, with one 12 h and 1 ms before | 70 |
| none in the 24 hours, with one 12 h after | 68 |
| the pixel is inside | 125 |
| the pixel is on the left edge | 69 |
| the pixel is on the right edge | 78 |
| the pixel is on the lower edge | 75 |
| the pixel is on the upper edge | 74 |
| the pixel is on a centre, lower left | 39 |
| the pixel is on a centre, lower right | 43 |
| the pixel is on a centre, upper left | 36 |
| the pixel is on a centre, upper right | 34 |
| the lower left cell has no number, `none` | 42 |
| the lower right cell has no number, `none` | 40 |
| the upper left cell has no number, `none` | 37 |
| the upper right cell has no number, `none` | 33 |
| the lower left cell has no number, `leave`, and a tree asks for the quantity | 28 |
| the lower right cell has no number, `leave`, and a tree asks for the quantity | 23 |
| the upper left cell has no number, `leave`, and a tree asks for the quantity | 35 |
| the upper right cell has no number, `leave`, and a tree asks for the quantity | 36 |
| a cell without a number has the weight 0, and a tree asks for the quantity | 153 |
| no cell that counts has a number, `leave` | 32 |
| no cell that counts has a number, `leave`, and one with the weight 0 has | 39 |
| a cell has a number in some images and not in others, and a tree asks for the quantity | 38 |
| the answer is above 0 | 149 |
| the answer is below 0 | 146 |
| the answer is 0 | 103 |
| an exact half above 0 | 58 |
| an exact half below 0 | 64 |
| the second zone has a forest too | 120 |
| the forest of the first zone is not the first forest | 194 |
| trees: 1 | 84 |
| trees: 2 | 81 |
| trees: 3 to 20 | 193 |
| trees: 100 or more | 40 |
| a tree of one leaf | 141 |
| a way of five splits or more | 322 |
| the second node of a split has the smaller number | 351 |
| the way goes to a node that is not the next one | 386 |
| a leaf is -1,000,000,000 | 225 |
| a leaf is 0 | 323 |
| a leaf is 1,000,000,000 | 183 |
| a limit is -1,000,000,000,000,000,000 | 119 |
| a limit is 1,000,000,000,000,000,000 | 153 |
| feature 1 is 0 : 0 | 41 |
| feature 2 is 0 : 0 | 34 |
| feature 3 is 0 : 0 | 33 |
| feature 5 is 0 : 0 | 39 |
| feature 6 is 0 : 0 | 33 |
| 0 : 0 with a limit of 0, 1 or -1 billionths | 67 |
| the root is whole | 73 |
| the root is not whole | 215 |
| the root is not whole, and the limit is within a billionth | 156 |
| feature 0: s is above 0 | 267 |
| feature 0: s is 0 or below | 42 |
| feature 0: s is below 0, and its square is larger than the number below the root | 38 |

A split on the way of the pixel, with the feature at its limit or beside it:

| Feature | At its limit | Above it by a billionth or less | Below it by a billionth or less |
|---|---|---|---|
| 0 | 70 | 83 | 82 |
| 1 | 44 | 110 | 82 |
| 2 | 49 | 109 | 69 |
| 3 | 37 | 97 | 74 |
| 4 | 58 | 105 | 81 |
| 5 | 41 | 96 | 84 |
| 6 | 39 | 81 | 79 |
| 7 | 82 | 55 | 71 |
| 8 | 93 | 62 | 79 |
| 9 | 76 | 74 | 71 |
| 10 | 89 | 77 | 62 |
| 11 | 70 | 76 | 66 |
| 12 | 73 | 62 | 67 |
| 13 | 81 | 70 | 62 |
| 14 | 84 | 78 | 77 |
| 15 | 74 | 80 | 55 |
| 16 | 80 | 61 | 73 |
| 17 | 79 | 79 | 57 |
| 18 | 94 | 71 | 76 |
| 19 | 73 | 87 | 51 |
| 20 | 70 | 68 | 69 |
| 21 | 67 | 76 | 74 |
| 22 | 78 | 62 | 63 |
| 23 | 75 | 82 | 62 |
| 24 | 80 | 62 | 67 |
| 25 | 76 | 72 | 60 |

Refused, each 21 times or more: Tree: no tree; Place: x1 > x2 or y1 > y2; Tree: 100,001 nodes; Tree before Scale; Tree: a split leads to itself; Zone before Tree; Zone: the zone of a forest is 0 or 101; Tree: a leaf is -1,000,000,001; Tree: feature 26; Size: 21 zones; Time before Weather; Time: two weather images have one time; Place: a centre is out of range; Tree: feature -1; Tree: one split names a node twice; Weather before Place; Weather: the same in an image outside the 24 hours; Tree: a leaf that nobody names; Tree: a tree without a node; Tree: a split leads to a node below 0; Size: 101 weather images; Scene: a band is 65,536; Time: a weather image is before the one before it; Tree: a limit is out of range; Tree: 1,001 trees; Place: y1 = y2; Tree: one split names a node twice, and nobody names another one; Size: 21 forests; Tree: a part that is cut off and is a loop; Weather: a number is -1,000,000,000,000,000,001 or 1,000,000,000,000,000,001; Place: the pixel is left or right of the centres; Scale: a is 0 or 1,000,000,001; Place before Zone; Place: the pixel is below or above the centres; Tree: a part that is cut off and whole in itself; Zone: two forests of one zone; Size before Scene; Tree: a loop: a split leads to a node before it; Tree: a wrong tree in a forest that is not the model; Scene: a band is -1; Tree: two splits name one node; Tree: a split leads to a node that does not exist; Time: the time of the pixel is out of range; Tree: two splits name one node, and nobody names another one; Scale: b is 0 or 1,000,000,001; Time: the time of a weather image is out of range; Zone: a zone is 0 or 101; Place: x1 = x2; Zone: a zone twice; Scene before Time; Tree: a leaf is 1,000,000,001.

**Two faults at once.** For each two names that are neighbours in the order, each of these faults of the one is put beside each of the other: 184 pairs, each once or more with every seed. In each of these questions both faults are there: without the checks of the first name the answer is the second one.

*With trees as texts.* In 2,000 questions with seed 1, of which 1447 are refused, and 186 have a number. Each case occurs in at least 20 questions for the seeds 1 to 10, and both programs agree on all of them. Each wrong form of a text is alone in 16 questions, and beside each fault of *Zone* and of *Scale* once or more with every seed: 406 questions of different kinds. A change by chance puts in, takes away or exchanges a character or a line.

| Case | Questions |
|---|---|
| a text of the root alone | 456 |
| a text of three lines | 439 |
| a text of 15 lines or more | 434 |
| a text with a node number above 2^63 | 39 |
| each split of a text has a leaf as its first child | 147 |
| each split of a text has a leaf as its second child | 156 |
| a text whose sides go down equally far, seven lines or more | 52 |
| texts and lists of nodes in one forest | 343 |
| a text in a forest that is not the model | 500 |
| 20 texts or more | 53 |
| a limit below 0 in a text | 599 |
| a limit with nine digits after the point | 620 |
| a limit with more zeros at its end than needed | 389 |
| a limit of 10^9 or -10^9 in a text | 316 |
| a leaf below 0 in a text | 640 |
| a leaf with six digits after the point | 656 |
| a leaf with more zeros at its end than needed | 414 |
| a leaf of 1000 or -1000 in a text | 409 |
| a number that is used begins with 00 | 499 |
| a used number is -0.0 | 397 |
| a number that is not used is below 0 | 580 |
| a number that is not used has more than nine digits after the point | 597 |
| a number that is not used has no point | 654 |
| the name of feature 0 in a text | 398 |
| the name of feature 1 in a text | 372 |
| the name of feature 2 in a text | 339 |
| the name of feature 3 in a text | 359 |
| the name of feature 4 in a text | 348 |
| the name of feature 5 in a text | 369 |
| the name of feature 6 in a text | 355 |
| the name of feature 7 in a text | 313 |
| the name of feature 8 in a text | 338 |
| the name of feature 9 in a text | 328 |
| the name of feature 10 in a text | 334 |
| the name of feature 11 in a text | 332 |
| the name of feature 12 in a text | 347 |
| the name of feature 13 in a text | 334 |
| the name of feature 14 in a text | 316 |
| the name of feature 15 in a text | 329 |
| the name of feature 16 in a text | 330 |
| the name of feature 17 in a text | 337 |
| the name of feature 18 in a text | 345 |
| the name of feature 19 in a text | 352 |
| the name of feature 20 in a text | 331 |
| the name of feature 21 in a text | 340 |
| the name of feature 22 in a text | 344 |
| the name of feature 23 in a text | 338 |
| the name of feature 24 in a text | 335 |
| the name of feature 25 in a text | 328 |
| the pixel goes to a second child in a text | 171 |
| one change by chance, and the text is refused | 171 |
| one change by chance, and the text has another meaning or none of its own | 32 |
| a wrong text: the number of a node is another one | 22 |
| a wrong text: the number of a node far down is another one | 22 |
| a wrong text: the number of a node has a leading zero | 22 |
| a wrong text: no bracket after the number of a node | 22 |
| a wrong text: blanks before the number: one less or none | 22 |
| a wrong text: blanks before the number: one or two more | 22 |
| a wrong text: two blanks between words | 22 |
| a wrong text: no blank between words | 22 |
| a wrong text: a blank at the end of a line | 22 |
| a wrong text: a tab for blanks | 22 |
| a wrong text: a name that is none of the 26 | 22 |
| a wrong text: a name that is only the beginning of one of the 26 | 22 |
| a wrong text: a name in other capitals | 22 |
| a wrong text: the two children have different names | 22 |
| a wrong text: the root has another name | 22 |
| a wrong text: a line without a name | 22 |
| a wrong text: the signs of the two children are exchanged or the same | 22 |
| a wrong text: another sign | 22 |
| a wrong text: a line without a sign | 22 |
| a wrong text: the two children have different limits | 22 |
| a wrong text: a limit with ten digits after the point | 22 |
| a wrong text: a limit with no digit on one side of the point | 22 |
| a wrong text: a limit with a plus, two signs or two points | 22 |
| a wrong text: a limit with an exponent | 22 |
| a wrong text: a limit out of range | 22 |
| a wrong text: a line without a limit | 22 |
| a wrong text: a leaf with seven digits after the point | 22 |
| a wrong text: a leaf with no digit on one side of the point | 22 |
| a wrong text: a leaf with an exponent | 22 |
| a wrong text: a leaf with a plus, two points or no number | 22 |
| a wrong text: a leaf out of range in the text | 22 |
| a wrong text: a leaf without a star | 22 |
| a wrong text: a split with a star | 22 |
| a wrong text: a star in another form | 22 |
| a wrong text: no blank before the star | 22 |
| a wrong text: the second child with all below comes first | 22 |
| a wrong text: the lines go across and not down | 22 |
| a wrong text: a line is missing | 22 |
| a wrong text: a node is missing with all below it | 22 |
| a wrong text: a line stands twice | 22 |
| a wrong text: one line below a leaf | 22 |
| a wrong text: two lines below a leaf with a star | 22 |
| a wrong text: an empty line | 22 |
| a wrong text: a second tree behind the first | 22 |
| a wrong text: the last newline is missing | 22 |
| a wrong text: words behind the last newline | 22 |
| a wrong text: no text | 22 |
| a wrong text: a return before the newline | 22 |
| a wrong text: a comment behind a line | 22 |
| a wrong text: a line that is a comment | 22 |
| a wrong text: a number that is not used has an exponent | 22 |
| a wrong text: a number that is not used has two points | 22 |
| a wrong text: a number that is not used is none | 22 |
| a wrong text: N or E is below 0 | 22 |
| a wrong text: a number that is not used is missing | 22 |
| a wrong text: the root without its number in brackets | 22 |
| a wrong text: the number in the brackets has a wrong form | 22 |
| a wrong text: a number in brackets in another line | 22 |

**Planted faults.** 137 wrong copies of `stored_forest.py` were asked the 2,000 questions of kind `list` of seed 1, and 58 with a wrong reader of texts those of kind `text`. All were found. The fewest of the first, but for the order of the refusals: only the second node is looked at 10; mean over time with the missing as 0 11; only the first node is looked at 11; each tree rounded 12; a split may lead to itself 15.

- *Leaves*: a leaf of -10^9 - 1 is taken 21; a leaf below 0 is refused 1035; a leaf of 10^9 is refused 440; a leaf of 10^9 + 1 is taken 21; a leaf up to 10^12 is taken, also below 0 42.
- *Tables that are no tree*: no look at the names 126; a node may be named twice by one split 21; two splits may name one node 21; a node may be named twice 42; nobody has to name a node 42; nobody has to name a leaf 21; a part that is cut off is taken 21; only the number of the names is counted 42; only one split more leaves than splits is asked 42; only that all are reached from node 0 42; a split may lead to itself 15; to a node before it 21.
- *The order*: two neighbouring names exchanged, at least 21 each. In 39 copies only one part of the checks of a name has another place: from 2 to 42.
- *Texts*: the number of the node is not looked at 33; only that the number is even or odd 18; the number in 64 bits 8; the number in floating point 4; a leading zero in the number 17; blanks before the number are not looked at 38; blanks: too many are taken 17; blanks: too few are taken 21; more blanks between words are taken 19; a blank at the end of a line is taken 18; a tab is a blank 15; any name is taken (feature 0) 54; the beginning of a name is enough 18; capitals do not count 18; the root may have any name 19; the name of the second child is not looked at 18; the limit of the second child is not looked at 40; the limits are compared as numbers of six places 18; the sign is not looked at 18; < and >= are taken 3; first and second child exchanged 131; the next feature 128; more than nine digits of a limit are cut 18; more than six digits of a leaf are cut 18; limits in floating point 98; leaves in floating point, rounded down 21; limits of six places 121; a limit without its sign 107; a leaf without its sign 107; zeros at the end are not put in 119; the sign is lost before 0.x 85; .5 and 5. are taken 36; a plus is taken 5; an exponent is taken in a used number 18; an exponent is taken in an unused number 22; two points in an unused number are taken 24; any word is taken as an unused number 78; N or E below 0 is taken 23; V of a split below 0 is refused 484; a missing unused number is taken 35; the number in brackets may be missing 9; the number in brackets is not looked at 20; brackets are taken in all lines 18; no blank before the star is taken 21; two stars are taken 6; an empty line is passed over 19; a missing last newline is taken 18; a last line without newline is dropped 18; a return is taken 18; comments are cut 20; comment lines are passed over 18; lines after the tree are taken 45; missing lines at the end: the leaf is 0 1; a text of another form is the leaf 0 1179; only texts of the model are read 312; the range of the text is not looked at 36; a wrong text is refused before Zone 224; a wrong text is refused after Scale 112.

**Not tested.** `ValueError`. Two names of a refusal at once that are not neighbours in their order. Characters outside ASCII. A stored table: none was read.
