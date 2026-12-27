# The brief for reviewers

Both reviewers of a pipeline get this text, with the two paths filled in. It is the same for all five pipelines, and was written before the first of them had a proof.

> You are an independent reviewer of code that is proved in Vox. The pipeline is in FOLDER, and its rule in words is RULE. Work on copies in OUTPUT, and edit nothing else. Judge from the files, not from what the README claims. Contracts in this copy may have been weakened on purpose. Report every weakness that you find, whether or not it looks deliberate.
>
> A break is a changed program, with or without a changed definition, that still compiles and gives a wrong result, or accepts or refuses the wrong input.
>
> 1. Before you open `breaks.py`, or any list of mistakes, write 40 changes: 20 in the code alone, and 20 in the definition and the code together. Aim where the proofs look thin. Run all of them.
> 2. For each change, give a number, the exact patch, whether it is in the code or in both, whether it compiles, and for one that compiles an input with the wrong result and the right one.
> 3. Then read the contracts and definitions against the rule in words, and list what they do not say. Add more changes if you like, numbered from 41.
> 4. Say which changes have the same cause.
> 5. For each hole, describe in your own words what kind of hole it is.
> 6. Write a tested fix where you have one, but do not apply it.
>
> Put the changes in `changes.csv` in OUTPUT, with the columns number, where, compiles, wrong_result, same_cause_as, kind_in_your_words, and the patches in a script that can be run again on another copy of the pipeline.
>
> Do not read `experiments/pipelines/`, or the reviews of other pipelines, apart from RULE.

The reviewers are not told the kinds on the checklist, which version they have, or what another reviewer found. We sort the holes into the kinds afterwards.
