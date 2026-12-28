# What the five pipelines showed

The results of the [plan](README.md), written on 28 December 2026 after the fifth pipeline. Each step is in the [log](log.md), and the numbers are in [pipelines.csv](pipelines.csv), [holes.csv](holes.csv) and [labels.csv](labels.csv). A change is *accepted* when no proof rejects it. An example may still find it.

## The predictions of the plan

| Question | Predicted | Found | |
|---|---|---|---|
| Reuse | 25 to 45% in at least four of five | 9, 16, 11, 46 and 13% in version 1 | wrong |
| Composition | *composition* and *contract* more than half of the new lines in at least four | at most 31% in any | wrong |
| Weak contracts | 80% of the holes fit eight kinds | 37 of 55 causes, 67% | wrong |
| | *same mistake twice* is the most frequent | 33 of 55 causes | right |
| Checklist | version 2 rejects at least half of what version 1 accepted | 68 of 86 | right |
| Faults | a new one in at least three pipelines | in all five | right |

## 1. Where proved code is still wrong

Reviewer 1 wrote 40 changes for each pipeline, 20 in the code alone and 20 in definition and code together. Reviewer 2 did the same against version 2.

| Accepted | code alone, of 100 | definition and code, of 100 |
|---|---|---|
| reviewer 1's changes, version 1 | 18 | 68 |
| the same changes, version 2 | 18 | 0 |
| reviewer 2's changes, version 2 | 24 | 14 |

The changes to the code alone that are accepted are in what no proof covers, the reading and printing, or they make the program stop or never end. So the proof does what it says. The definition is where mistakes stay. When the program follows a wrong definition, the proof agrees with both.

What helps is to say each figure a second time, on the values of the input and in other words. This closed all 68. It is a second specification, and not a second program: the proof makes the two agree for every input.

It does not end the search. Reviewer 2 aimed at version 2 and found 14 more. A third reviewer of A got 20 of 40 past version 3, 10 of them in the runner and 6 by the same mistake in both descriptions.

## 2. The checklist, or only a second look?

Version 2 had more work than version 1. For A and D, drawn by lot, an agent took a second look without the list. Accepted, in definition and code together, of 20 each:

| | A, reviewer 1 | A, reviewer 2 | D, reviewer 1 | D, reviewer 2 | all 80 |
|---|---|---|---|---|---|
| version 1 | 14 | 17 | 13 | 15 | 59 |
| second look, no list | 7 | 15 | 4 | 4 | 30 |
| with the checklist | 0 | 11 | 0 | 2 | 13 |

About half goes with a second look, and the list takes away more than half of the rest. This is two pipelines, and the two are not alike: in A version 2 was built on the second look, and in D another agent took the second look and version 2 did not build on it. In D the second look found one hole that the author with the list had missed.

## 3. What reuse depends on

Reuse does not grow with the library. B and D had the same library and reused 46% and 13%. B is made of means, shares and largest values, for which the library was written. The labels say why it is low elsewhere: 57 to 60% of the new lines state or calculate the rule of the pipeline, 19% could be in a library, and 20 to 24% are contract or composition. Two agents labelled the 1,324 items of version 1 apart and agree on 94% of the lines. In B 60% is general.

From one pipeline to the next reuse changes by up to 35 points. By the plan's own rule, five are too few to say what is usual.

## 4. Kinds of holes

Two kinds were missing in the checklist: *the runner is not proved*, and *the program may stop or never end*. They are 16 of the 55 causes, and two more are outside the proofs in other ways. Version 3 of E, C, B and D moves most of the runner into the proof, and leaves 25 to 43 lines. The runner of A has 87.

The reviewers found 49 of the 50 holes that we planted. The one that was missed is a law that was not there, about the range of a score. This measures only kinds that we knew.

## 5. Faults in CoRE Stack

There were new faults in all five, #970 to #973, #976 to #978, #980 to #985 and #988. All were found by writing the rule in words and trying it on data, before a proof began. None was found by a proof. This agrees with what we saw in the audit: reading finds the faults, and the model keeps the repairs.

## What this does not show

- Authors, reviewers and labellers are the same model. They may share what they do not see. A person with the same brief would tell more than a sixth pipeline.
- Changes written against one version favour the others. That is why both reviewers' numbers are given.
- Authors of version 3 knew all changes, so its low numbers (at most 3 of 80) say that the repairs hold, and nothing about new changes.
- The kinds of holes were given by one agent, the lead, and not checked by a second.
- All rules come from one system. An error in the science shows nowhere here.
