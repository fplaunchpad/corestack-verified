# Log

What was done under the [plan](README.md), in order. Times are in IST.

## 27 December 2026

- **Inputs.** All five pipelines have inputs for Chintamani, so none is replaced. This is a check that they exist, not that they are right.

  | | Published layers, one feature read | Earth Engine, metadata only | Missing |
  |---|---|---|---|
  | A | water bodies (2,676) | | |
  | B | wells, cropping intensity, drought, NDVI of crops and trees (114 watersheds each) | | |
  | C | water bodies, villages (443), employment works (84,891) | | rivers and canals under the names that we tried, so the type of a water body is left out |
  | D | | district boundaries, yearly land cover GLC-FCS30D | |
  | E | | 20 maps, roads, land cover | |

- **Order**, by the command in the plan: A, E, C, B, D.
- **Second look without the list** in two of the five, by `random.Random('second look 20261227').sample('ABCDE', 2)`: D and A.
- **Library frozen** for A at the tag `library-A`. The block that builds one map from several stays out of it, and can be proposed in step 8.
- **Downloaded**, with KC's approval, to the git-ignored `native/build/pipelines/`: eight published layers (45 MB) and, from Earth Engine, 20 maps and the roads around Chintamani (24 MB) and the district with its land cover in 2005, 2010, 2015 and 2020 (4 MB). `sources.tsv` there has the address and checksum of each. The employment works were fetched without the names of observers and the links to photographs.
- **Rules in words for all five** are written at the same time, before the first proof. The plan does not say when the rules are written. Boundaries and rules are then fixed without knowing how the earlier proofs went. The proofs stay one after another.
- **A, rule** written and read against the source. In a trial in Python it gives the published areas for 2,652 of 2,676 bodies, and the project's own figures for the 93 watersheds that have no body cut at the edge. The four choices that change the calculation are arguments, so nothing waits for an answer.
- **A, predictions** committed before the proof.
- **What the author sees:** the rule, the boundary, `native/library` and `native/areas`. Not the checklist, the plan, or the other pipelines, as their later versions show what reviewers had found.
- **A, faults from writing the rule:** #970 to #973, each run again on revision `800ff992`. #972 and #973 have fixes (#974, #975). The rule found them, before any proof.
- **A, version 1 and the second program** started, by two agents that do not see each other's work.
- **B, C, D and E, rules** written, read against the source, and committed. Each was tried in Python on Chintamani or its district, and agrees with the project's code where that can run, but for faults that are listed. Three have their open choices as arguments, and D also refuses what cannot be answered. So no proof waits for an answer.
- **Faults from writing them:** #976 to #978 (C), #980 to #982 (B), #983 to #985 (D), #988 (E), each run again on revision `800ff992`. #976, #980 and #984 have fixes (#979, #986, #987). Smaller ones are in the `faults.md` of each pipeline.
- **Second programs for E, C, B and D** start now. They come from the words alone and do not use the library, so the order of the proofs does not matter to them. The proofs keep the order A, E, C, B, D, since each may add blocks to the library for the next, and that is one of the things measured.
- **C, part D** (water bodies and census) can be compared on made-up points only, since the census file is not public.
- **E** has no map of NDVI, and the maps of land cover here are of a later version than the code reads. So it is compared with the project's functions and not with a published map.
- **A, version 1** proved and saved with the tag `A-v1`: both entries, all arguments, refusals and results in one contract. Rebuilt and its mistakes rerun by the session that runs this plan. The author took 14 minutes and 212,000 tokens. Much of the later figures is calculated by running the definition itself, so the proof cannot find a mistake there, only laws and examples can. That is worth following in the other pipelines.
- **A, next**, at the same time: an agent weakens five contracts for each reviewer, and the author takes a second look without the checklist.
- **A, second program** finished ([reference/water](../../reference/water/README.md)), in 20 minutes and with 184,000 tokens. `native/water/compare.py` runs it against version 1: 6,091 inputs, among them Chintamani from pixels and from the layer, have the same 1.49 million values, and 101 bad inputs are refused by both. This is a test. The points where the second author found the words unclear were read in the same way by both.
- **A, a point of the rule that may not be meant:** in a published layer, a water body with an extent of 0 and no water in any year counts as missing and not as dry. From pixels the same body is dry. No body in Chintamani is like this. Left as it is, since the rule is fixed before the reviews.
- **B, C, D and E, second programs** finished: [indicators](../../reference/indicators/README.md), [villages](../../reference/villages/README.md), [deforestation](../../reference/deforestation/README.md), [suitability](../../reference/suitability/README.md). Each agrees with the examples of its rule, and with CoRE Stack's own functions but for differences that are known faults or choices. They are tests. Cost: 192,000, 153,000, 204,000 and 209,000 tokens. Each README lists where the words of the rule left room. Those points are settled in the rules before the proofs start.
- **D, a correction to the faults:** a map without numbers can also come from the application stage, not only from the test. See `published.py`.
- **A, planted holes** are ready, five for each reviewer. The first reviewer has started on version 1.
- **A, second look without the checklist** (tag `A-v1b`). No wrong answer in version 1. The author made 813 small changes to the definition, one at a time: of 755 that compile, Vox or a law rejects 590, only a test finds 158, and 7 change no result. Laws were added for the figures, the acceptance of inputs and the order of pixels: definition 413 to 422 lines and law 250 to 835, by the author's count, with the code as before. 52 planted mistakes are rejected, among them 5 of the 10 that only an example caught before, and 5 are still caught only by examples. It agrees with the second program on the same 6,091 inputs. This step took 292,000 tokens and 38 minutes.
- **A, reviewer 1** attacked a copy of version 1 with five planted holes, in 20 minutes and with 147,000 tokens. All five were found. The unchanged program was right on about 3,040 inputs. We ran the 40 changes on the versions without planted holes ([holes.csv](holes.csv)):

  | Of the 40 changes, accepted by | in the code alone | in definition and code | all |
  |---|---|---|---|
  | the weakened copy | 9 of 20 | 17 of 20 | 26 |
  | version 1 | 1 of 20 | 14 of 20 | 15 |
  | version 1b, the second look without the list | 1 of 20 | 7 of 20 | 8 |

  The change in the code alone that is left is in the runner, which is not proved. We had predicted 12 to 20 accepted by version 1, and that the second look would reject less than a quarter of them. It rejects 7 of 15, so that prediction is wrong. Of all 60 changes that count, version 1 accepts 33 and version 1b 18. Change 56 weakens the contract itself and is left out. Five changes had to be written again for the versions without planted holes, with a control that passes.
- **A, version 2, with the checklist** (tag `A-v2`), in 30 minutes and with 116,000 tokens. Definition and shipped code are as in version 1b, and the laws are new. Of the author's first 28 planted mistakes, the laws of version 1b accepted 20. Law lines go from 835 to 1,231, with 244 lines of helpers for the proofs. The one-token slips in the definition that only a test found go from 158 to 0. Of reviewer 1's 60 changes, which the author has not seen, version 2 accepts 3. All three are in the runner, which is not proved. Of the first 40 it accepts 1, against 15 for version 1 and 8 for version 1b. This does not say yet how it does against new changes. Reviewer 2 will show that.
- **A, reviewer 2** starts on version 2 with five planted holes. Four of them are those planned before any review, moved to where version 2 has its contracts. The fifth is another of the same kind, since version 2 guards the first place by about a dozen laws. Decided before the review: a change is accepted when the proofs pass, as was counted for version 1. Whether the examples or the random tests find it is noted beside it.
- **A, reviewer 2** attacked a copy of version 2 with five planted holes, in 16 minutes and with 213,000 tokens. All five were found. The unchanged program was right on 3,022 inputs. We ran the changes on the versions without planted holes, with a control that passes. Changes to code that the planted copy had rewritten were written again with the same mistake.

  | Of the first 40 changes, accepted by | in the code alone | in definition and code | all | reviewer 1's, for comparison |
  |---|---|---|---|---|
  | the weakened copy | 7 of 20 | 13 of 20 | 20 | 26 (copy of version 1) |
  | version 1 | 0 of 20 | 17 of 20 | 17 | 15 |
  | version 1b, the second look without the list | 0 of 20 | 15 of 20 | 15 | 8 |
  | version 2, the checklist | 0 of 20 | 11 of 20 | 11 | 1 |

  Of all 50, version 1 accepts 25, version 1b 22 and version 2 17. Of these 17, change 41 is in the runner, and 32, 44 and 45 need a direct call, since the runner always makes tables of the right size.

  **What this corrects.** By reviewer 1's changes, the checklist left 1 hole of 15. By reviewer 2's, it leaves 11 of 17. Reviewer 1 had read the laws of version 1, and reviewer 2 those of version 2, so each aimed at the gaps of the version in front of them. Neither number alone says how good version 2 is. Changes written against an old version flatter a new one, and changes written against the new version favour the old one.

  Several of the 11 use the same trick: a law states a figure exactly for a special input, such as one pixel, one body or one year, and the change is wrong only for the others. In the code alone nothing got through in any version, apart from the runner. The contract says that the answer is the one of the definition, and that holds.
- **A, version 3** (tag `A-v3`), in 55 minutes and with 329,000 tokens. The definition and the proved calculation are as in version 2. New are a second description of every result, written in another way and proved equal for all accepted input; a proof that an input is refused exactly when one of 24 named reasons holds; and a proved order of the printed numbers. Law lines go from 1,205 to 1,648 and definition lines from 382 to 676, by `count.py`. Of the 110 changes of both reviewers, version 3 accepts two, 20 and 55 of reviewer 1. Both are in the reader, and with both the program notices that it has read something else and stops without a result. The reviewers' changes were known to the author, so this does not say what a third reviewer would find.
- **A, reuse.** 78 lines of the library are used, for missing values and rounding. That is 8.7% of the proved lines of version 1 and 2.5% of version 3. We had predicted 30%, between 22 and 38, for version 3. `levels`, `shares` and `means` were thought to fit and did not: the first is longer than three limits written out, and the other two do not take numbers above 63 bits. The laws added after each attack also make the share smaller, without any change in what is reused.
- **Outside the plan, decided on 27 December 2026 before it is done:** a third reviewer, who has seen nothing, attacks version 3 with the same brief and with no planted holes. The question is whether a second description ends the search for gaps, or whether each reviewer finds the next one. We expect 0 to 3 of the first 40 to be accepted, outside the reader and the printing.
- **E is next.** The library is tagged `library-E` and is that of A. The plan says that blocks may be added after each pipeline. We leave that until after E, so that A and E are measured against the same blocks.
- **A, reviewer 3** attacked version 3, unchanged and with no planted holes, in 19 minutes and with 254,000 tokens. The unchanged program was right on 9,000 inputs. We ran all 49 changes again, with the same result. Of the first 40, version 3 accepts 20:

  | Of the first 40 changes, accepted by version 3 | in the code alone | in definition and code | all |
  |---|---|---|---|
  | reviewer 1 | 1 of 20 | 0 of 20 | 1 |
  | reviewer 2 | 0 of 20 | 0 of 20 | 0 |
  | reviewer 3 | 10 of 20 | 10 of 20 | 20 |

  The 10 in the code alone are all in the runner, which is not proved. All 9 changes to the proved calculation are rejected. Of the 10 in definition and code, 6 are in the calculation (21, 22, 24, 26, 27 and 29) and 4 in the text that is read or printed (30 to 33). Of all 49 it accepts 29.

  **What this corrects.** We expected 0 to 3 outside the reader and the printing, and there are 6, or 7 with change 10, where the runner checks one input and calculates with another. A second description does not end the search. It rejects a slip in one of the two, and a reviewer who has read both makes the same mistake in both. Each of the 6 needs a change in two definitions that are written differently, which is less likely to happen by accident. We did not measure how likely.

  **What three reviewers show together.** Each one finds about as many holes in the version in front of them as the one before (15, 11 and 20 of 40), and hardly any of an earlier reviewer's changes still get through. So the number of accepted changes measures the reviewer's reading as much as the proof. What does not move is the proved calculation: with the definition left alone, no reviewer has changed it unnoticed in versions 1 to 3.
- **E, version 1** (tag `E-v1`), in 26 minutes and with 305,000 tokens. 500 lines of definition, 440 of law and 479 of proved code, by `count.py`. All sections of the rule are in it. We ran it again: 52 of 52 examples, 1,500 random cases against a second program by the same author, all pixels of Chintamani, and 59 of 59 planted mistakes. Reuse: `values`, `rounding`, `shares` and `levels`, 270 lines or 16% of the proved lines. We had predicted 37%, between 28 and 46, so that is wrong again. The new lines are within what was predicted. `levels` was expected to fit the tables with limits and did not, since a distance is not a whole number, and it is used for the names of directions only. `codes` and `mode` did not fit either.
- **E, planted holes** for reviewer 1, made by the lead before the review, in a copy: accepted only says that the input is acceptable (One direction); nothing about the first site (Length or outside); nothing about the sites after a refusal (Empty after a refusal); no law about the range of the final score (Same mistake twice); and the class of land is left out of the comparison, while the README says it is defined (Claims too much). The kinds are those of A's first reviewer.
- **E, version 1 against the second program** ([against_proof.py](../../reference/suitability/against_proof.py)). 2,674 accepted maps with 28,072 pixels and 3,896 sites, and 548 refused ones: every number is equal. The two were written from the words of the rule, by agents that did not see each other's work. One thing is written differently and is not in the rule: land without a class has the class 0 in the proof and -1 in the second program. This is a test, not a proof.
- **E, reviewer 1** attacked the weakened copy of version 1 in 28 minutes and with 192,000 tokens. Four of the five planted holes were found. The fifth, a missing law on the range of the final score, was not named. The reviewer says in general that few laws tie the definition to the rule. The unchanged program was right on all inputs. We ran the 54 changes on version 1 without the planted holes:

  | Of the first 40 changes, accepted by | in the code alone | in definition and code | all |
  |---|---|---|---|
  | the weakened copy | 14 of 20 | 17 of 20 | 31 |
  | version 1 | 6 of 20 | 17 of 20 | 23 |

  Of the 6 in the code alone, 3 are in the default tables and 2 in the runner, which are not proved, and one makes the program stop. Of all 54, version 1 accepts 32. We had predicted 13 to 20 of the first 40, so 23 is outside. "None or one in the proved code alone" holds. That most holes are the same mistake twice holds too: 17 of 23. For A, version 1 accepted 15. The definition of E is longer, 500 lines against 363, and the program runs large parts of it as they are, so that the proof adds nothing there. The author had said so.
- **E, version 2, with the checklist** (tag `E-v2`), in 83 minutes on a busy machine and with 236,000 tokens. The program that runs is as in version 1. Definition 730 lines, law 1,338 and proved code 913, by the author's count, and 432 of the code lines are proofs that return a witness. 270 lines are reused, 8.3%. The checklist led to 26 reasons to refuse, one for every refused input, and to a second description of labels, scores, distances and sites. Of one-token slips in the definition, 415 that compile, version 1 rejects 256 and version 2 412, by the author's count. The other 3 change no result. A script can fail while its law holds, which was so for about 54 of the 256. We ran it again: 52 of 52 examples, 1,500 random cases, all pixels of Chintamani at two limits of NDVI, and the second program on 1,317 accepted maps and 294 refused ones, with every number equal.
- **E, reviewer 1's changes on version 2.** The author had not seen them. Version 2 accepts 6 of the first 40, against 23 for version 1, and 6 of all 54, against 32. We had predicted 0 to 5, so 6 is just outside. All 17 changes to definition and code together are rejected. The 6 are those in the code alone that version 1 accepted: 3 in the default tables, 2 in the runner and one that stops the program. None of them is in what is proved. One change (40) was written again for the types of version 2, with the same mistake.
- **E, planted holes** for reviewer 2, made by the lead before the review, in a copy of version 2 that passes all its examples: accepted only says that the input is acceptable (Refuses everything); nothing about the class of land and the scores outside the area (Length or outside); the areas of the rows of 10 m need not be as many as those rows (Unlinked argument); the sites are right only when the caller asks for weights that add up to 100 (Empty hypothesis); and a site may be without an answer at any time (One direction). The kinds are those of A's second reviewer.
- **E, reviewer 2** attacked the weakened copy of version 2 in 16 minutes and with 238,000 tokens. All five planted holes were found. The unchanged program was wrong only through a planted hole. We ran the 48 changes on version 2 without the planted holes, where seven were written again with the same mistake:

  | Of the first 40 changes, accepted by | in the code alone | in definition and code | all |
  |---|---|---|---|
  | the weakened copy | 16 of 20 | 5 of 20 | 21 |
  | version 2 | 7 of 20 | 0 of 20 | 7 |

  Of the 7, 3 are in the default tables, 3 in the runner, and one stops the program. Of all 48, version 2 accepts 10, and the other three are of the same kinds. Changes 41 and 42 change nothing: they are inputs that only the planted copy accepts wrongly. We had predicted 8 to 14 of the first 40, so 7 is just outside, on the good side. For A it was 11. **No change to the definition got through version 2, from either reviewer (0 of 40).** Two things weaken this. The planted holes drew 14 of the first 40 changes to themselves. And reviewer 1 of E, with fewer laws in front of them, had put 17 shared mistakes past version 1, so the laws of version 2 did more here than those of A, but the next reviewer may aim elsewhere, as the third of A did.
- **E, version 3** (tag `E-v3`), after both reviews, in 98 minutes on a busy machine and with 281,000 tokens. The definition of version 2 is unchanged. New are the default profile stated a second time and proved equal, the numbers of the files defined and their reader and writer proved, and `run` total. What is not proved goes from 120 lines to 30: the bytes of numbers, the arrays that are made, and what is printed. Definition 1,017 lines, law 2,293 and proved code 1,219. Reuse is 270 lines or 5.6%, where we had predicted 20%, between 12 and 30.
- **E, all changes of both reviewers on version 3.** It accepts none: 0 of reviewer 1's 54 and 0 of reviewer 2's 46 that change something. We had predicted 0 to 3. 23 of them were written again for the new text by the author. We read them, and they make the same mistakes. Six of these moved from the runner into the proved reader or writer. Put into the 30 lines that are left, two mistakes still pass: a missing value read as 0, which an example finds, and a stop where the arrays are made, which nothing finds. We ran it again: 69 of 69 examples, 1,500 random cases, all pixels of Chintamani at two limits of NDVI, 1,334 accepted maps against the second program, and 120 of 120 planted mistakes.
- **E against A.**

  | Accepted, of 40 | A | E |
  |---|---|---|
  | reviewer 1 on version 1 | 15 | 23 |
  | reviewer 1 on version 2 | 1 | 6 |
  | reviewer 2 on version 2 | 11 | 7 |
  | both on version 3, of 80 | 1 | 0 |
  | planted holes found | 5 and 5 | 4 and 5 |
  | reuse, versions 1 to 3 | 8.7, 3.6, 2.5% | 16.0, 8.3, 5.6% |

  In both, most of what is written is law, and the library helps little with it. No third reviewer is planned for E, so it does not say what a new reader would find in version 3. For A that was 20 of 40.
- **C, predictions** committed before any proof ([predictions](C/predictions.md)). The library was still under repair: of four new blocks, a reviewer kept two (filled arrays, lists from a file) and sent two back to pipeline A (groups by key, lists by place), as they had one user or none. The tag `library-C` follows, before the author starts.
- **Library for C** (tag `library-C`): the eight blocks and two new ones, `fill` and `spelled`. A reviewer made 24 changes to four new blocks, and 9 gave a wrong result and were accepted: 2 in the code alone and 7 in definition and code. After the repair the proofs reject 20, two went away with their block, and two pass: one may stop the program early, and one is only slower. The laws added in the repair have had no review. In proved lines, suitability loses 216, the library gains 354 and water gains 61, so the move costs 199 lines until another pipeline uses the blocks.
- **C, version 1** (tag `C-v1`), in 27 minutes and with 319,000 tokens. 437 lines of definition, 625 of law and 655 of proved code, by `count.py`. All parts of the rule are in it. We ran it again: 112 of 112 checks of the examples, and 48 of 48 planted mistakes, 7 of these found by an example and not by a proof. It agrees with the [second program](../../reference/villages/README.md) in every number: 3,000 random inputs, 188 refusals and their nearest accepted inputs, 22 tables at the limits of length, and Chintamani with 48 choices of the arguments, 7.3 million numbers in all ([against_proof.py](../../reference/villages/against_proof.py)). Neither program was changed for this.

  Reuse: `values`, `rounding`, `shares` and `fill`, 210 lines or 10.9% of the proved lines. The build also compiles `best`, which nothing uses; with it the measure of the plan gives 316 lines or 15.5%. We had predicted 14%, between 8 and 22, so both are inside. It is the first of the predictions of reuse that holds. `best` was expected to fit in part and did not: a score that looks at the key first is a function made from other functions, and Vox does not see that two uses of it are equal. The author wrote sums and best lines by key anew, in 161 lines. That is what the prediction named as missing. Definition is 13 lines under what was predicted, law and code are inside.
- **C, planted holes** for reviewer 1, made by the lead before the review, in a copy that passes all examples and the author's 48 mistakes: a refusal may have the status of any check (Refuses everything); the results for bodies and points may be longer than their tables (Length or outside); the number of villages without figures is in no contract, while the README says that every number is defined (Claims too much); the flag for few works is free when the caller asks for `least` = 0 (Empty hypothesis); and no law ties the table of works to the number of counted works (Same mistake twice).
- **C, two at once:** reviewer 1 attacks that copy, and the author makes version 2 with the checklist. Neither sees the other.
- **C, version 2, with the checklist** (tag `C-v2`), in 16 minutes and with 169,000 tokens. The definition and the results of version 1 are unchanged. Definition 588 lines, law 1,154 and proved code 806, by the author's count. 210 lines are reused, 7.6%. The checklist led to a second description of every figure and of the eight checks, an input that is proved to be accepted, and a total function for all but making the arrays. We ran it again: 112 of 112 checks of the examples, and the same numbers as the second program on all the inputs of version 1 with another seed. By the author's run Vox rejects all 65 planted mistakes, 33 of them in definition and code.
- **C, reviewer 1** attacked a copy of version 1 with five planted holes, in 15 minutes and with 184,000 tokens. All five were found. The unchanged program was right on about 33,000 inputs, against a program that the reviewer wrote from the rule. We ran the 57 changes on version 1 without the planted holes, and on version 2, whose author had not seen them. Nine were written again for the text of version 2:

  | Of the first 40 changes, accepted by | in the code alone | in definition and code | all |
  |---|---|---|---|
  | the weakened copy | 12 of 20 | 13 of 20 | 25 |
  | version 1 | 4 of 20 | 12 of 20 | 16 |
  | version 2, with the checklist | 4 of 20 | 0 of 20 | 4 |

  Of all 57, version 1 accepts 25 and version 2 accepts 5. We had predicted 14 to 22 for version 1, with at most two in the proved code alone, and 1 to 7 for version 2. All three hold. The five that version 2 accepts are three in the runner, and two that never end or stop with an error. These two had to move, to the function that makes the arrays: the rest is total. The examples find one of the 12 shared mistakes that version 1 accepts.

  Of the 20 shared changes, version 2 rejects 12 by its new laws. The other 8 are those that version 1 rejects as well. Six of these stop at a proof in `bounds.ml` that does not fit the changed definition, which says little. The reviewer wrote three of the six again so that they pass there (41 to 43): version 1 accepts two of these, the new laws of version 2 reject both, and the third stops in both versions at a proof of step 5 that does not fit, though the law itself could hold. So for that one we do not know whether a law of version 2 contradicts it.
- **C, planted holes** for reviewer 2, made by the lead before the review, in a copy of version 2 that passes all its examples: a refusal may have the number of any check after the first that fails (One direction); there may be more flags for few works than watersheds (Length or outside); the share of SC and ST together is in the README and in no contract (Claims too much); the number of villages without figures is free with `carry` = 1 (Empty hypothesis); and no law speaks of the point that a body keeps (Same mistake twice).
- **C, reviewer 2** attacked that copy in 20 minutes and with 229,000 tokens. All five planted holes were found. The unchanged program was right on about 20,000 inputs, against a program that the reviewer wrote from the rule. We ran the 48 changes on version 2 without the planted holes, where two were written again:

  | Of the first 40 changes, accepted by | in the code alone | in definition and code | all |
  |---|---|---|---|
  | the weakened copy | 9 of 20 | 5 of 20 | 14 |
  | version 2 | 3 of 20 | 1 of 20 | 4 |

  Of all 48, version 2 accepts 5: two in the runner, two that stop the program, and one shared mistake. That one is a real hole of version 2: no law states how many lines the results have, so a definition without any line for the water bodies passes. We had predicted 6 to 13 of the first 40, so 4 is outside, on the good side. Ten of the first 40 went through the planted holes, so fewer were aimed at the rest, as in E.

  Of the 20 shared changes, 8 stop first in a file that is older than the laws on the meaning or belongs to the code (`bounds.ml`, `people_laws.ml`, `works.ml`, `works_laws.ml`). Whether a law contradicts them is not known. The author is asked to find out for version 3.
- **C, version 3** (tag `C-v3`), after both reviews, in 35 minutes and with 228,000 tokens. Definition 771 lines, law 1,649 and proved code 1,028, by the author's count. 210 lines are reused, 5.7%, where we had predicted 6%. The contract goes from the numbers that are read to the numbers that are written. The unproved runner has 40 lines, for the characters of the numbers and the names of the lines. We ran it again: 112 of 112 examples, 1,139 of 1,139 checks through the runner, 105 of 105 planted mistakes, and the same numbers as the second program on 3,000 random inputs, 188 refusals, 22 long tables and 48 settings for Chintamani.

  We ran the 105 changes of both reviewers on it, 16 of them written again for its text. The proofs reject 101. The other four stop the program or let it run for ever, for tables of one length or when a check fails: `Answer.run` makes the arrays, so it is not total. The examples find all four, as they try every length up to 40. Of the first 40 of each reviewer three are accepted, of 80. We had predicted 0 to 3.

  Every shared change is rejected. Of the 55, 20 stop first in a file that is older than the laws on the meaning, or in the code. The author changed the proofs of 15 such forms so that they fit the mistake. In each a law then contradicts it, so no law was missing. Two of the 15 hold only with an extra limit. This is the first pipeline where we know the difference between "a proof no longer fits" and "a law contradicts it" for the changes of the reviewers.

  All predictions for C hold but two: the second reviewer's changes, where version 2 was better than predicted, and the blocks that fit unchanged. `spelled` does not fit: it refuses a list of more than 1,000,000 things, where the rule gives such a table a status.

