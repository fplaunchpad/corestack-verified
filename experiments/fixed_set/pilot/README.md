# Pilot: one set of mistakes on five proofs

Run on 2026-12-29 and 2026-12-30, on commit 6e1d092, by the [rules](../RULES.md), which were not changed. This is a pilot: it gives times and shows where the rules are unclear. It says nothing yet about all proofs.

## Main findings

- 57 mistakes were planted, and 48 of them have an effect: a question was found with another answer.
- **In the code alone (depth 1):** where code and definition are apart, the proof of the code stops all 33. Where the code runs the definition, it stops 1 of 15, and the laws stop all 15.
- **In code and definition (depth 2):** some law contradicts 42 of 48. The other six are kinds 1, 2, 3, 4, 7 and 12 of indices, where no law says the rule again.
- **In code, definition, second statement and laws (depth 3):** the equations of the words stop 19 of the 20 mistakes in the two proofs that have them, and a law stops the twentieth. In the three proofs without such equations, the proofs together stop 8 of 28. The other 20 pass all proofs.
- **The examples** stop 45 of 48 and the second program 47 of 48, at every depth. The examples miss kinds 4 and 10 of villages and kind 6 of gamma. The second program misses kind 4 of farm_crops.
- One mistake that the search, the examples and the second program all miss does have an effect: kind 2 of village_texts, see below. The proofs stop it at every depth.
- No mistake with an effect passes everything. One is stopped by a single layer: kind 10 of villages at depth 3, only by the second program.

Against what the rules expected: the equations of the words did as expected, and so did the proof of the code where code and definition are apart. Where the code runs the definition, this layer cannot see the mistake, and the expectation for depth 1 does not hold. At depth 2 some law contradicts most mistakes. The examples miss few, and of the kinds 1, 2 and 10 only one.

This is five proofs, with one mistake of each kind. The three older proofs differ from the other two in more than the missing equations.

## How to read the numbers for tests

A mistake is among the 48 only when made-up questions or the examples show another answer. So the tests are measured on mistakes that tests can find, and 45 and 47 of 48 are too good by an unknown amount. The proofs are not used to choose the 48. The other 9 are not all harmless: kind 2 of village_texts gives a year for a text that has none, and only a reader saw it.

| Any layer that is a proof (code, laws or equations of the words) | Depth 1 | Depth 2 | Depth 3 |
|---|---|---|---|
| Stops, of the 48 with an effect that was found | 48 | 42 | 28 |
| Stops, of the 9 without one | 8 | 8 | 7 |

So a mistake that is in the code alone does not get past the proofs in this pilot. A mistake that is in every statement of the rule alike is another thing: what is proved is then the wrong rule. A proof can only see it where the rule is said once more in other words, as the equations of the words do. The second program sees it because another author has read the rule. It sees it only for the questions that are asked.

For the full run the rules need a better way to say that a mistake has an effect: for each one without a found question, either an input worked out from the counterexample of the solver, or a proof that no answer changes.

## The draw

[finished.csv](finished.csv) lists the folders of `native` and why some are left out. 48 are finished. [draw.py](draw.py) took five with the seed 20261229, once, before anything was planted ([draw.txt](draw.txt)): villages, village_texts, gamma, indices, farm_crops. They were done in this order.

For each proof the places of each kind were listed from the definition ([places](places)), and [picks.py](picks.py) took one of each kind with the same seed ([picks.csv](picks.csv)). There is no place for the kinds 4, 8 and 10 in gamma. So 57 of 60 mistakes were planted.

## What was planned and what was run

| | Planned | Run |
|---|---|---|
| Mistakes | 60 | 57; three kinds have no place in gamma |
| Changed versions | 180 | 149 built. 171 are [patches](patches), and 22 of these are the same as at depth 1, because the code is the definition |
| Search for an effect | up to 100,000 questions and the examples | 100,452 for villages, 105,437 for village_texts, 101,479 for farm_crops, 100,000 or 165,538 where a function of gamma or indices could be asked alone. For whole records of images 10,000, and 100,000 only when the first 10,000 showed nothing |
| Layers | each by itself | as planned. Three groups of checks were left out, see the end |

The mistakes are in [mistakes](mistakes), one file for each proof. [plant.py](plant.py) makes the changed files, [run.py](run.py) and [proofs.py](proofs.py) run the layers, [table.py](table.py) makes [results.csv](results.csv) and [effects.csv](effects.csv).

## Proofs, kinds and depths

Each letter is a layer that stops the mistake when it is run by itself: **C** the proof of the code, **L** the second statement and the laws, **W** the equations of the words, **E** the examples and tests, **S** the second program. `=` means planted once: the code runs the definition, so depth 2 is depth 1. `-` means that nothing stops it. Only village_texts and farm_crops have equations of the words.

### villages

| Kind | Depth 1 | Depth 2 | Depth 3 |
|---|---|---|---|
| 1 | CES | LES | ES |
| 2 | CES | LES | ES |
| 3 | CES | CLES | CLES |
| 4 | CS | CLS | CS |
| 5 | CES | LES | ES |
| 6 | CES | LES | ES |
| 7 | CLES | = | ES |
| 8 | CES | LES | ES |
| 9 | CES | LES | LES |
| 10 | CS | LS | S |
| 11 | CES | LES | ES |
| 12 | CES | LES | ES |

### village_texts

| Kind | Depth 1 | Depth 2 | Depth 3 |
|---|---|---|---|
| 1 (no effect found) | LW | = | W |
| 2 (no effect found) | LW | = | W |
| 3 | LWES | = | WES |
| 4 (no effect found) | LW | = | W |
| 5 | CES | LWES | WES |
| 6 | LWES | = | WES |
| 7 | LWES | = | LWES |
| 8 | LWES | = | WES |
| 9 | LWES | = | WES |
| 10 | LWES | = | WES |
| 11 | LWES | = | WES |
| 12 | CES | LWES | WES |

### gamma

| Kind | Depth 1 | Depth 2 | Depth 3 |
|---|---|---|---|
| 1 | LES | = | LES |
| 2 (no effect found) | L | = | L |
| 3 (no effect found) | C | L | - |
| 4 | no place | no place | no place |
| 5 | LES | = | LES |
| 6 | CS | LS | LS |
| 7 (no effect found) | L | = | L |
| 8 | no place | no place | no place |
| 9 (no effect found) | L | = | L |
| 10 | no place | no place | no place |
| 11 | CES | LES | ES |
| 12 | LES | = | LES |

### indices

| Kind | Depth 1 | Depth 2 | Depth 3 |
|---|---|---|---|
| 1 | CES | ES | ES |
| 2 | CES | ES | ES |
| 3 | CES | ES | ES |
| 4 | CES | ES | ES |
| 5 | CES | LES | ES |
| 6 | CES | LES | ES |
| 7 | CES | ES | ES |
| 8 | CES | LES | ES |
| 9 | CES | LES | LES |
| 10 (no effect found) | - | - | - |
| 11 | CES | LES | ES |
| 12 | CES | ES | ES |

### farm_crops

| Kind | Depth 1 | Depth 2 | Depth 3 |
|---|---|---|---|
| 1 | CES | LES | LWES |
| 2 | CES | LES | LWES |
| 3 (no effect found) | L | = | W |
| 4 | LE | = | LWE |
| 5 | CES | LES | LES |
| 6 | CES | LES | WES |
| 7 | CES | LES | WES |
| 8 | CES | LES | WES |
| 9 | LES | = | WES |
| 10 | LES | = | LWES |
| 11 | LES | = | WES |
| 12 | CES | LES | WES |

## What each layer stops

Only mistakes with an effect are counted. "Only" is the number of mistakes that no other layer stops.

**All 48 mistakes with an effect**

| Depth | Mistakes | code | laws | words | examples | second program | nothing |
|---|---|---|---|---|---|---|---|
| 1 | 48 | 34 of 48, only 0 | 15 of 48, only 0 | 7 of 20, only 0 | 45 of 48, only 0 | 47 of 48, only 0 | 0 |
| 2 | 48 | 3 of 48, only 0 | 42 of 48, only 0 | 9 of 20, only 0 | 45 of 48, only 0 | 47 of 48, only 0 | 0 |
| 3 | 48 | 2 of 48, only 0 | 13 of 48, only 0 | 19 of 20, only 0 | 45 of 48, only 0 | 47 of 48, only 1 | 0 |

**The 33 of them where code and definition are apart**

| Depth | Mistakes | code | laws | words | examples | second program | nothing |
|---|---|---|---|---|---|---|---|
| 1 | 33 | 33 of 33, only 0 | 0 of 33, only 0 | 0 of 9, only 0 | 30 of 33, only 0 | 33 of 33, only 0 | 0 |
| 2 | 33 | 2 of 33, only 0 | 27 of 33, only 0 | 2 of 9, only 0 | 30 of 33, only 0 | 33 of 33, only 0 | 0 |
| 3 | 33 | 2 of 33, only 0 | 7 of 33, only 0 | 8 of 9, only 0 | 30 of 33, only 0 | 33 of 33, only 1 | 0 |

**The 15 of them that were planted once**

| Depth | Mistakes | code | laws | words | examples | second program | nothing |
|---|---|---|---|---|---|---|---|
| 1 | 15 | 1 of 15, only 0 | 15 of 15, only 0 | 7 of 11, only 0 | 15 of 15, only 0 | 14 of 15, only 0 | 0 |
| 2 | 15 | 1 of 15, only 0 | 15 of 15, only 0 | 7 of 11, only 0 | 15 of 15, only 0 | 14 of 15, only 0 | 0 |
| 3 | 15 | 0 of 15, only 0 | 6 of 15, only 0 | 11 of 11, only 0 | 15 of 15, only 0 | 14 of 15, only 0 | 0 |

The program is the same at all three depths, so the columns of the examples and of the second program do not change with the depth.

## Mistakes with no effect found

| Mistake | Why, as far as we looked |
|---|---|
| village_texts 1: Z stays large in the name of a month | No name of a month has a z, so such a word is no month with a large or a small letter |
| village_texts 2: the character `:` behind 9 is a digit of a stamp | **It has one, which the search missed.** We wrote the stamp `2019-07-0:` by hand: the unchanged program finds no year in it, the changed one answers 2019. The question is `3 0 0 0 0 0 1 1 10 50 48 49 57 45 48 55 45 48 58 -1000000000000 0 0`. The made-up questions, the examples and the second program all miss it. At depth 3 only the equations of the words stop it |
| village_texts 4: a pattern without a list | The program does not reach this case |
| gamma 2, 7, 9 | The check of a certificate lets more pass. The answers to 100,000 windows are the same |
| gamma 3: missing rain of the window is 0 | The bounds are used only when the window has rain |
| indices 10: the last of two equal driest years | Both years have the same value, and only the value is given out |
| farm_crops 3: a missing number is taken as 0 | All four ranges in which it is used hold 0 |

These nine are in the tables above, and not in the counts, which go by the search alone. With the stamp written by hand, kind 2 of village_texts would be the 49th mistake with an effect. The proofs stop some of them all the same.

## Smallest input for each mistake

The inputs, both answers and the counts are in [effects.csv](effects.csv). "Smallest" means the fewest numbers or characters among the questions that were asked. It is not proved to be the smallest there is. For whole records of images it gives the years and sizes, and the first place in the line of answers that differs. The record itself comes from the seed in [proofs.py](proofs.py).

## Controls

- The unchanged proof of each of the five passes every layer. The search finds no other answer for the unchanged program (villages, village_texts, gamma, indices, farm_crops: 0), and the comparison finds no difference.
- Each comparison sees a mistake planted on purpose: all twelve kinds of villages, nine of village_texts, five of gamma, eleven of indices and ten of farm_crops give a difference.
- A solver that gave up was not counted. This happened twice, for 8.3 and 11.3 of farm_crops, in a file that the mistake does not touch, while five builds ran at once. Both were run again and that file passed.

## Times

| Proof | Unchanged, all layers but the second program | One changed version, middle | Machine |
|---|---|---|---|
| villages | 120 s | 101 s | x86_64 Linux |
| village_texts | 298 s | 183 s | x86_64 Linux |
| gamma | 13 s for Vox, and about 32 s for Lean once | 16 s | arm64 Mac |
| indices | 13 s | 12 s | arm64 Mac |
| farm_crops | 123 s | 51 s | x86_64 Linux |

A changed version is built from the first changed file on. Several were built at once, so the times are higher than for one alone. The search took longer than the proofs: about 5 to 9 minutes for 100,000 windows of gamma with eight processes, and about 5 minutes for 10,000 records of indices with seven.

## Where the rules are unclear, and the reading taken

1. **Finished folder.** A direct child of `native` with a definition and a proof of its own. Folders without two written reviews count as finished. `source` is left out as a group of joins.
2. **Kinds 1 and 2 meet** for whole numbers: `<= 57` changed to `< 57` is also one less. Kind 1 changes the sign of a comparison, kind 2 adds one to a constant.
3. **Kind 5.** First and last are two places. **Kind 6.** Each expression of an index is one place.
4. **Kinds 1 and 10 meet** at a limit between two classes. Such a place is in both lists.
5. **What is depth 1 when the code is the definition?** 22 of 57 mistakes. The change then stands in code and definition at once, and the proof of the code cannot refuse it. Counting these at depth 1 makes that layer look weaker than it is, so they are also counted apart.
6. **What belongs to depth 3?** A law that says the changed rule again is changed with it. A law that says something else stays as it is, and if the mistake contradicts it, this is a stop by the laws. Where no law says the rule again, the text of depth 3 is that of depth 2: kinds 1, 2, 3, 4, 7, 10 and 12 of indices. For these, "depth 3" is no more than depth 2. Kind 5 of farm_crops is also like this: the second statement takes the free square from the definition.
7. **Hints and small lemmas** that only help the solver are repaired without a change of meaning, at the depth where they first fail. One such hint of village_texts, kind 5, is in a file that the rules leave as it is. That file is refused for the missing hint. The equations of the words refuse the same mistake for a real reason, so no count changes.
8. **Contracts.** The files that `build.sh` writes for village_texts and farm_crops hold the contract and the equations of the words. They stay as they are and count as one layer, W.
9. **Several layers in one file.** `handover.ml` of gamma holds definition, laws and code. The function that is refused decides the layer. `bounds.ml` of villages holds ranges that the code needs, and counts as proof of the code. So C can stop a mistake at depth 2 or 3 there.
10. **An equation of the words refuses every change of a word**, also one without an effect. That is why W stops kinds 1, 2 and 4 of village_texts, for which no input was found.
11. **A mistake can make a check weaker without a wrong answer.** Gamma checks a certificate that its code has made. With kinds 2, 7 and 9 the check lets more pass, and the code makes the same certificates as before. Only the laws in Lean see this.
12. **Kind 11, farm_crops.** The place was noted as "the first reason of the points", which is not exact enough. The reading taken: whether the line has no watershed is asked of the list of points.
13. **Only the first error of a file is shown** by the compiler, so a second refusal in the same file is not seen. A layer is stopped or not, and the tables do not depend on it.
14. **The numbers of millionths** in kind 9 of indices are in the proof in Vox and in one in Lean, and no machine links the two. The Lean part does not change with any mistake of indices.

## What was not run

- `runner_test.py` of village_texts and farm_crops. It tests `run.ml`, which reads and writes the text and which no mistake changes.
- The list of marks and the sums of the files in `build.sh`. They would refuse any changed file.
- The parts of the proofs of indices in Lean, for the reason in 14.
- No number here says how often people make such mistakes, nor whether the rules are right for land and water.
- I had read the README of gamma before planting, and it names two mistakes of its own. I had also read the first lines of the README of farm_crops. The files `breaks.py` and the reviews were not read before the places were listed and picked.
