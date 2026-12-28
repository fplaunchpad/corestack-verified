# Reviews of the proofs made with the shorter plan

Each proof gets two reviewers, one after the other, and a repair after each. A reviewer writes 40 wrong versions before looking at ours: 20 in the code alone, 20 in definition and code together. The table counts those that are accepted and give a wrong result.

| Proof | Review | Code alone, of 20 | Definition and code, of 20 | Wrong figures in the program itself |
|---|---|---|---|---|
| [Water use](../../../native/water_use/README.md), version 1 | first ([changes](water_use_1/changes.csv)) | 5 | 11 | none |

**The question**: does a proof that starts with the checklist and a second statement of every figure do as well at its first review as version 2 of the [five pipelines](../../pipelines/results.md) did? There the first reviewer got 0 of 100 changes to definition and code past version 2, and the second 14 of 100.

**Water use**: no. 11 of 20 were accepted. Eight are about reading and printing: which word is which argument, where a year stands, which lines are written, when the text has ended. Three are about the growth of plants: a function that both statements share, and a translator from Vox to Lean that reads comments in another way than the compiler. The figures that were said twice without a shared function held in all cases that the reviewer tried.

Reviewers of later versions do not read this folder.
