# Only the program code is changed: what does the statement still accept?

31 December 2026, repository at commit d0be2b5. The rules were written before the runs: [protocol.md](protocol.md). Every change: [changes.csv](changes.csv).

## Result

**Of 189 changes in the code that were shown to give another answer, the proof as handed over accepts 0.** The exact 95% interval for this share is 0.0% to 1.9%. With each text counted once, as two proofs share files, it is 0 of 172 (0.0% to 2.1%). No solver gave up.

The proof accepts 11 of the 226 changes. For none of them was another answer found, and reading says why: all 11 give the same answer as before.

Outside the proof it is the reverse. In the few lines that read the files and call the program, 23 of 25 changes with another answer are accepted (74.0% to 99.0%), and one more was found by hand. No statement speaks of these lines, and the READMEs say so. The 5 refused ones stand in job.ml of completions, where Vox checks what is handed to a proved function.

So in this sample no wrong program passed because the statement about its code was too weak. Two things stay open: whether the definition itself is right, which this measurement does not touch, and the code around the proof.

## Counts

| | Changes | Refused | Refused: total | Gave up | Accepted | Another answer shown | Of these accepted | No effect found | Of those shown, found by the tests |
|---|---|---|---|---|---|---|---|---|---|
| places | 46 | 38 | 3 | 0 | 5 | 34 | **0** | 12 | 34 |
| completions | 42 | 40 | 2 | 0 | 0 | 34 | **0** | 8 | 31 |
| spei | 44 | 39 | 3 | 0 | 2 | 40 | **0** | 4 | 40 |
| pattern_engine | 47 | 39 | 5 | 0 | 3 | 39 | **0** | 8 | 39 |
| farm_water | 47 | 42 | 4 | 0 | 1 | 42 | **0** | 5 | 42 |
| **code together** | 226 | 198 | 17 | 0 | 11 | 189 | **0** | 37 | 186 |
| outside the proof | 31 | 5 | 0 | 0 | 26 | 25 | **23** | 6 | 25 |

*Refused: total* means that the compiler refuses the change because a function said to be total could raise or not end. Put aside for faults of types: places 46, completions 70, spei 17, pattern_engine 27, farm_water 30. They are in no count.

- The tests of the build find 186 of the 189. The 3 they miss (completions.turn.middle, completions.always.middle, completions.skip.first) stand in deforestation/classes.ml. The proof refuses them.
- The proof also refuses 26 changes for which no other answer was found. Some are wrong only on a question that nobody asked, and some are right programs without a proof.
- 199 of the 215 refusals stand in the changed function itself: most functions carry a law of their own. For 96 of the 226 changes it says that the result is that of the definition, for 105 it says something else, and 25 stand in a function without a law of its own. A later law refuses those, or they have no effect.

## Accepted, and the same answer

| Change | Place | Why it has no effect |
|---|---|---|
| places strict.last, places more.middle, places less.middle, places unguard.middle, spei strict.middle, spei start.middle, pattern_engine strict.middle | answer_code.ml:34, sphere_code.ml:46, shape_code.ml:110, writing.ml:16, index.ml:100 | a short way or a guess: it is proved equal to the definition, and when it is not taken or is wrong the program runs the definition itself, only slower |
| places start.middle | nearest_code.ml:40 | the number only says how far away a point may be passed over; each number that the law allows gives the same answer |
| pattern_engine drop.first, andor.first | key_tree.ml:23 | a remainder is from 0 to below the divisor, so the changed condition is always true |
| farm_water strict.middle | mosaic.ml:23 | proved equal to the definition; the number at the edge is out of range on both sides |

A mistake in a short way costs time, and no law speaks of time.

## Accepted, and another answer: all outside the proof

| Change | Place | Question | Before | After |
|---|---|---|---|---|
| places more, spei more, pattern_engine more | run.ml:22, run.ml:32, run.ml:30 | the program is called without the names  ... | ends with 1 | ends with 2 |
| places less, spei less, pattern_engine less | run.ml:22, run.ml:32, run.ml:30 | the program is called without the names  ... | ends with 1 | ends with 0, as if all went well |
| places raise | run.ml:23 | no room on the disk for OUT | ends with 3 | ends with 2 |
| completions more | job.ml:82 | index_of 1 0 16 1 17 2 30000 1 2 30000 3 ... | -10000000000 ... | ends with 2, "bad line" |
| completions swap | job.ml:99 | sown 9 8 1 4 100 8 10 11 8 8 10 11 8 ... | percent 300 3200 7 ... | refused |
| completions unguard, raise | job.ml:77, job.ml:73 | index_of 1 5 10 62 67 1 30000 1 30000 1  ... | -10000000000 ... | ends with 2, "bad line" |
| completions skip | job.ml:69 | density_of -3 2 3 6 1 1 1 1 1 1 0 35 35  ... | 47 0 0 62500 ... | 0 0 625000000 0 |
| completions refuse | job.ml:111 | target 2 1 0 1 0 30000 0 0 | -1 -1 | 0 0 |
| completions field | job.ml:69 | density_of 0 5 10 100 1 1 1 0 1 0 0 30 0 ... | 42 625000000 ... | 42 0 0 625000000 0 |
| spei raise, pattern_engine raise | run.ml:32, run.ml:30 | the program is called without the names  ... | ends with 1 | ends with 3 |
| farm_water more, less, drop, sign, start | run.ml:23, run.ml:19 | numbers 1 1 1 1 1 1 1 -10000000000000000 ... | 00009c584c49 ... | ends with 3 |
| farm_water field | run.ml:18 | numbers 1 1 1 2 1 2 1 -9998999999 -10000 ... | 00009c584c49 ... | ends with 3 |
| farm_water raise | run.ml:36 | 3 0 2098 0 -1000000000000000000 -1000000 ... | 0 -100000000 ... | ends with 3 |
| completions strict | job.ml:75 | index 1 0 1 1 2 1 40000 30000 30000, the ... | 80,000 numbers | ends with 2, "bad line" |

The worst are the three of completions that end well with a wrong figure: *refuse* reads a gap in the map as a value, *skip* loses a figure of the row, *field* shows one figure for another. Next is *less* in places, spei and pattern_engine: a call without file names ends with 0, as if all went well.

## What was done

Five proofs were drawn by lot from 34. A script split what runs into *specification* (all that the written-out theorems name) and *code* (the rest), and listed each place where one of 16 changes fits. The first, middle and last place were taken. For the proof, the compiler calls of the build were made again from the changed file up to the last file of theorems, without checksums, tests or other checks. For the answers, the changed program was built without the checks of Vox and compared with the unchanged one, on up to 23,585 (places), 16,737 (completions), 13,794 (spei), 97,580 (pattern_engine), 61,251 (farm_water) questions. The unchanged programs passed the same way through proof, comparison and tests, with no difference.

## Limits

- Five proofs, one list of changes, one place of each change at the start, middle and end. Somebody who wants to deceive would not choose like this. The interval treats the changes as independent draws, which they are not.
- A language model wrote the programs, the proofs, this list and the scripts.
- A definition that also runs counts as specification and was not changed. By words of text the code is about 56% of what runs in places and farm_water, 42% in completions, 26% in pattern_engine and 20% in spei. A mistake in the rest changes the statement, not only the code.
- "Another answer" includes no answer in the time allowed. 2 changes (`pattern_engine.swap.first`, `pattern_engine.field.last`) count only because a test of 100,000 watersheds did not end in 10 minutes. The answer may be right and late. Without them it is 0 of 187.
- 8 of the 189 were shown by the tests of the build and not by the fresh questions.
- "No effect found" is no proof, except where the table says that the statement gives equality.
- The solver and the compiler are trusted here. A fault in them would look like an accepted or refused change.

The departures from the protocol stand at its end.
