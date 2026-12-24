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
