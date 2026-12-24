# Experiments with fresh agents

Each agent saw only its brief and the files named in it.

## Does the library help someone else write a specification?

Two agents specified the change in well depth from the same description ([TASK.md](welldepth/without/TASK.md)), [one](welldepth/with/WellDepth.lean) with our general modules and [one](welldepth/without/WellDepth/Spec.lean) without them. We then scored both against CoRE Stack's code before and after the fix of 11 December 2026 (`d339b68f`), with [score.py](welldepth/score.py).

* The two specifications agree on all 1,500 random watersheds.
* Both reject the old code where only part of the aquifer yield is known, and both accept the new code when at least half is known.
* Both miss the team's rule that there is no answer when less than half is known. The description does not mention it, and both notes list it as an open decision.
* The library saved nothing here: 427 lines with it and 441 without, in about the same time.

This is one small calculation and one agent on each side. The description was written by someone who had seen the fix, and it says that the aquifer map has gaps.

    (cd experiments/welldepth/with && lake build) && (cd experiments/welldepth/without && lake build)
    python experiments/welldepth/score.py BACKEND_GIT experiments/welldepth

## What does Vox give for the five-day rain loop?

[fresh.ml](vox/fresh.ml) adds the five days afresh and [running.ml](vox/running.ml) keeps a running total. With integers, Vox proves for both that reads are in bounds, that the total is that of the five days before the day, that it is never negative, and that the wetness class is right. It rejects all 17 deliberate breaks of the code ([breaks.txt](vox/breaks.txt)). It accepts the same mistake made in both the code and the specification.

With floats, Vox accepts the running total and checks only the bounds. It does not find that the total goes below zero (#18). So it checks code that we ship in OCaml, but it cannot check CoRE Stack's Python or rounding. The wetness class is as far as this goes: the runoff formula is not included.

    python3 experiments/vox/breaks.py

## Does writing a specification bring out more decisions than a review?

We took three calculations that the team later changed. Fresh agents described each from the code before the change. For each, two agents wrote a Lean specification from the description and two reviewed it, and all handed in at most 15 decisions to confirm. Two scorers, who were not told the method, compared the shuffled lists with what the team decided. Everything is in [decisions](decisions).

| Of the 16 decisions, raised by | Specification | Review |
|---|---|---|
| Groundwater (5) | 2 and 2 | 3 and 2 |
| Seasonal figures (4) | 0 and 0 | 0 and 0 |
| Structure site (7) | 2 and 1 | 3 and 3 |
| Mean tokens for an agent | 68,000 | 43,000 |
| Mean time | 3 min 27 s | 59 s |

* Writing a specification did not bring out more. Reviews raised 11 of 32 (two agents, 16 decisions), specifications 7 of 32.
* The scorers agree on 88 of 92 marks. The other four are on one threshold value, which is not in this table.
* Most of the 16 were raised by nobody. In particular, nobody questioned the unit of the groundwater volumes.

This is a pilot: three cases from one project, two agents on each side, the same model everywhere. The author of the answer sheets knew the changes, and nobody else checked the sheets. A few entries still said "the specification", which one scorer noticed. The descriptions are neutral on purpose, so they hide what real data would show. All four lists for the seasonal case ask whether an unfinished year may be used, which both scorers counted as a different question.

## Does a checklist from the library help a reviewer?

A fresh agent wrote a one-page checklist from the general modules of the library, without seeing any CoRE Stack code. Twelve agents reviewed code from before our fixes, with 15 faults that we had reported. Half of them had the checklist. Two scorers, who were not told about it, marked the reviews. Everything but the code is in [checklist](checklist).

| | Checklist | No checklist |
|---|---|---|
| Reported faults found, of 30 (15 faults, 2 agents) | 28 | 28 |
| of these, faults that the checklist asks about, of 16 | 16 | 16 |
| Mean tokens for an agent | 62,000 | 61,000 |
| Mean time | 75 s | 73 s |

* The checklist made no difference. The test was too easy to show one: reviewers without it already found every fault that it asks about.
* A single reading by a model finds nearly all the faults in this code that took us a day. This is the baseline that specifications have to beat.
* Two windows that are a day off, which we knew of but had not reported, were found more often with the checklist: 2 or 3 of 4, against none. This is too few to conclude from.
* Neither scorer marked a finding as wrong. The scorers read the code but did not run it.

The reviewers were told that there are faults to look for and had at most 1,540 lines each. We chose the files because we knew of faults in them. The scorers are the same model as the reviewers and may share its mistakes.

## Does a Lean specification, used as a test oracle, keep a fix in place better than tests do?

This experiment says nothing about formal verification of the code, because no guard verified the code. All three kinds run the Python on chosen inputs and compare figures. That is testing, which can show a fault but never that there is none. Between the three ways of testing we found no difference that matters, and the test was too easy to rule one out. We took three past fixes in CoRE Stack and had fresh agents write three kinds of guard for each: ordinary tests, a second calculation in plain Python, and a Lean specification with theorems. The guards were frozen and then met later versions of the code: the real ones, and 54 written by agents who never saw the guards. Of 70 runs on faulty code, tests and the Python reference each stopped 69 and Lean 70. No guard rejected a correct change. The proofs did not stop any fault themselves. A Lean guard, like the Python reference, runs the code on chosen inputs and compares figures, and its theorems are about the specification, never about the Python. What the proofs added over the Python reference is a check on the specification, for example that splitting a pond between watersheds loses no area. No writer reports that a proof exposed an error. Two of the six say that a proof shaped the specification, in both cases in how it is written or what it treats as missing. Lean took about one and a half times the tokens and more than twice the lines.

| | Tests | Python reference | Lean specification |
|---|---|---|---|
| Code before the fix, stopped | 6 of 6 | 6 of 6 | 6 of 6 |
| Fix undone by an agent, stopped | 33 of 34 | 33 of 34 | 34 of 34 |
| New fault by an agent, stopped | 28 of 28 | 28 of 28 | 28 of 28 |
| Fix undone in the project, stopped | 2 of 2 | 2 of 2 | 2 of 2 |
| All scored faults, stopped | 69 of 70 | 69 of 70 | 70 of 70 |
| All faults with the five left out, stopped | 76 of 80 | 78 of 80 | 78 of 80 |
| Correct changes by agents, rejected | 0 of 36 | 0 of 36 | 0 of 36 |
| Real change with the same figures, rejected | 0 of 2 | 0 of 2 | 0 of 2 |
| Real change of the definition, rejected | 2 of 2 | 2 of 2 | 2 of 2 |
| Runs where the guard or the code crashed | 0 | 0 | 0 |
| Mean tokens to write | 50,736 | 51,853 | 76,234 |
| Mean time to write | 126 s | 139 s | 308 s |
| Mean lines, without blanks and the library | 193 | 216 | 493 |
| Theorems, all six guards | 0 | 0 | 96 |
| Median time to run | 0.4 s | 0.3 s | 3.4 s |

Each count is over two guards of each kind per case, so 70 runs are 35 versions. The runs and the script for the table are in [durability](durability), with the [rules](durability/RULES.md), which were fixed first, and the [five faults left out](durability/DROPPED.md), which were chosen before any guard ran on them. The guards and the versions follow AGPL code and are not in this repository.

* The one scored miss came from the choice of inputs. A shortcut gives a fixed area to pixels of 10 m and 30 m. The two guards that passed it had tried neither size. Both Lean writers had tried both sizes, and none of the four others had. With two writers of each kind, this is a hint at most.
* In the project itself, the pixel area fix was undone 14 hours later, perhaps on purpose. All six guards for it reject that change, which is the same code as before the fix.
* All six guards for the soil case also reject a later change that adds a land-cover class on purpose. A guard of any kind has to be updated when the definition changes. We did not measure what that costs.
* With the five faults left out, Lean and the Python reference are level at 78 of 80. One of the five passes both Lean guards and is stopped by one Python reference.
* We expected tests to stop fewer of the new faults. They stopped all of them.
* The guard writers knew what the fix was, and each function is short and gives figures that can be compared directly. This is why nearly everything was stopped.
* The fair comparison is Lean against the Python reference. The tests were limited to 25 examples without generated inputs. The Lean writers could also use our library.
* The theorems do not cover everything in a specification. The accuracy of the sine series is not proved in general, two theorems assume that sine falls from row to row, and reading the input is only tested.

Two agents reviewed this section and its table against the raw runs. One ran all the guards again and the other rebuilt the Lean projects. The counts held, and the text was corrected.

This is a pilot: three functions from one project, two of them about the area of a pixel, one real later version each, and the same model for every guard and every change. Three newer fixes had no later version and were passed over. File reading was replaced by small stand-ins.

The one scored miss is what one expects of testing: the fault was there, and two guards had not tried an input that shows it. A proof about the code covers every input that its assumptions allow. The [five-day rain loop](#what-does-vox-give-for-the-five-day-rain-loop) is the one place where we have this: Vox proves the integer code itself, and rejects all 17 breaks with no chosen inputs.

What remains open is whether such a proof keeps fixes in place in this code, and at what cost. It would still need assumptions about the inputs and a model of what pandas and floating point do, and a correct rewrite may break it. The cost of that repair is the question to measure.
