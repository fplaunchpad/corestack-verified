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
