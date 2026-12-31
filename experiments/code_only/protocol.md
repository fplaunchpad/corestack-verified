# Protocol: only the program code is changed

Written on 2026-12-31 18:10 IST, before any change of the list was made or run. State of the repository: commit d0be2b5.

Done before this was written: the draw, one build of each of the five unchanged proofs, and five changes by hand in one function of farm_water, to see how the compiler reports a proof, a type, a loop and a raise. They are not counted.

## Question

Only the code of a proved program is changed. No specification, law, contract, test or meaning of a checksum is touched. How often does the statement as handed over accept a program that gives a wrong answer?

## Proofs

Drawn by [scripts/draw.py](scripts/draw.py) with the seed 20261231 from 34 folders ([draw.txt](draw.txt)): **places, completions, spei, pattern_engine, farm_water**. In the list is each folder directly below native whose build.sh writes out a contract, and which has a first and a second review. Left out are the five of the pilot and the join.

## Code and specification

Decided by [scripts/split.py](scripts/split.py), function by function, before the runs. The result is in code.txt.

1. *Running*: what is reached from run.ml, and for completions from job.ml. What stands in `ghost_ (...)`, in types and in attributes does not run.
2. *Specification*: what the types of the theorems name that build.sh writes out (contract.ml, words.ml, letters.ml, premises.ml, completions_contract.ml), and all that these definitions name in turn. Also each file that the READMEs or its name call definition, second statement or laws: the name is spec, laws, plain, meaning or says, or ends in one of these.
3. *Code* is what runs and is no specification, in all files that build.sh compiles, also those of other folders, but not the array library of Vox. Only the body of a function is changed, never its type, its ghost parts or its measure for ending.
4. *Outside* are run.ml, and job.ml of completions. The READMEs say that they are not proved. They are program code, but no statement speaks of them. They are changed too, and counted apart.

So in farm_water, places, spei and pattern_engine the functions of the definition that also run are specification, as the contract names them. What is left as code there is reading, writing, and the quicker programs. In spei this is little, and it is nearly the same text as in pattern_engine: both use the reader and writer of a third folder.

## The list of changes

Made by [scripts/change.py](scripts/change.py) from the tree of the expression.

| | Change |
|---|---|
| 1 strict | a comparison made strict or loose: `<` and `<=`, `>` and `>=` |
| 2 more | a whole number in the code one more |
| 3 less | a whole number in the code one less |
| 4 swap | two arguments beside each other exchanged; also the two parts of a pair, and the two sides of `-` and `/` |
| 5 turn | the two branches of an `if` exchanged |
| 6 unguard | `if c then a else b` becomes b: a refusal or special case is left out |
| 7 always | `if c then a else b` becomes a |
| 8 drop | the last term of a sum, difference, `&&` or `\|\|` left out |
| 9 andor | `&&` and `\|\|` exchanged |
| 10 sign | `+` and `-` exchanged |
| 11 skip | `x :: rest` becomes rest: one thing of a list is left out |
| 12 start | a 0 that is an argument or the first value of a name becomes 1 |
| 13 refuse | `Some x` becomes None, and true and false are exchanged |
| 14 field | another field of the same record is read, the next that has a fitting type |
| 15 loop | a function calls itself with the arguments it was given: no end |
| 16 raise | a branch raises an exception |

For each change the places in the code of a proof are listed in the order of the build and of the text. Taken are the first, the middle (number n/2 of n, from 0, rounded down) and the last. If the text with a change has a fault of types it is put aside and counted, and the next place is taken: from the first on, from the middle on, and from the last back. After 12 faults in a row that position is given up. A place is taken only once. Outside the proof only the middle place is taken. So there are at most 48 changes in the code of each proof and 16 outside.

A fault of types is any error of the compiler when Vox's checks of refinements are switched off, except that a function "is partial but expected to be total" or "cannot be total". That is part of what Vox promises, and it counts as refused, with the word *total* beside it.

## What is recorded for each change

**a. Does the proof refuse it?** Each compiler call of build.sh is noted once for the unchanged proof. For a change these calls are made again in a copy, from the changed file on, with the same options, up to the last file of theorems written out by build.sh. The rest of build.sh is not run: that takes away the checksums, order.txt, trusted.py, marks.py, glue.py, the compiling of the second statement alone, all tests, and what Lean proves. The first error ends it: *refused*. If the solver gave up (a limit of time or of resources, or "unknown"), it is run again alone with ten times the time and no limit of resources; if it gives up again the result is *gave up*, and that is not refused. No error: *accepted*.

**b. Does the answer differ?** The changed program is built without Vox's checks, for refused changes too. A raise is then planted by a primitive that is said to be total; so is a loop that the compiler does not build, as both show where the place is reached. It is compared with the unchanged program: the bytes given out, what is printed, and the exit code. No answer in the time allowed is another answer. Questions: the made-up ones of the folder's own comparison (against_reference.py), with seeds that no file of the folder names, 8101 and on, and more than the build asks. Then the questions of the folder's examples and tests. For each difference one question alone is kept, the shortest that was found.
If neither shows a difference it is *no effect found*. For an accepted change I then look for a question by reading, with at most 30 minutes in all; such a question is marked *by hand* and is counted apart.

**c. Why** an accepted change with another answer passes, in one line: no law about it; a law about a step that is not tied to the answer; silent on refusals; silent on ending or raising; code outside the proof.

**d. Do the tests of the whole build find it?** The test programs that build.sh runs, on the changed program, one after the other until one ends with an error. Checks of the text of a file are no tests.

## What is reported

- Main share: accepted with another answer, of all changes in the code (without *outside*) for which another answer was shown. With the exact interval of Clopper and Pearson for 95%.
- The same with *outside*, and the same with each text of a change counted once, as spei and pattern_engine share files.
- For each proof: changes, refused (by a refinement, by *total*), gave up, accepted, with another answer, no effect found, found by tests.
- All accepted changes with another answer, by name, with the question.

The interval treats the changes as drawn at random and independent of each other. They are not: they stand at chosen places in five programs. It says how much the count alone leaves open.

Expected: nothing accepted with another answer in the code; everything accepted outside.

## Controls

The unchanged proof passes a and d, and shows no difference in b. Changes outside have to be accepted in a.

## Departures

Written here with the time, as they happen.

- 18:26: the made-up questions of spei contain some that take a minute each. Asked are at most 6,000 of the lines with fresh seeds, evenly chosen by their number in small files, so that a loop is found soon. The number of questions for each proof stands in README.md.
- 18:26: two of the eight seeds of farm_water stop the question maker itself with a division by zero (8102 and 8103); these two are left out.
- 18:26: the list of places was made once, before any change was run, and 2, 4, 1, 1 and 6 of the 48 positions in the code of places, spei, pattern_engine, farm_water and completions stay empty for faults of types or because fewer places exist.
- 18:36: one changed program (places.turn.last) took 30 GB of memory. The runs of places and completions were stopped, and begun again with at most 8 GB for a program; running out of memory is another answer. Results already written were kept, but not that of this change.
- 18:35: the test of the runner of places lets a run last 2 minutes. The unchanged program needs more there when other work runs on the machine (seen in the control). A copy of this test with 20 minutes is used, and nothing else is changed in it.
- 18:58: spei was split over two machines, because its questions take long.
- 19:26: the test of the runner of spei makes a file of 2^50 bytes, which the disk of the test machine cannot hold. The test stopped there with an error of its own, which was first counted as "found" for changes that got so far (seen because it named an accepted change, spei.strict.middle). Its files were put into the file system in memory, and the tests of these changes were run again.
- 19:58: two processes worked in one folder for spei.out.less and spei.out.raise. Both changes were run again from the start, each alone in its folder.
- 20:20: the control "changes outside have to be accepted" was wrong for completions: Vox also checks job.ml where it calls a proved function, so five changes there are refused. The controls of the unchanged proofs passed.
- Two processes ran beside each other for some proofs, and a give-up would have been run again alone; there was none.
- 21:35: one file was written to the temporary folder of the machine where the summary was made, against the instructions for this work, and removed at once. It held only counts.
