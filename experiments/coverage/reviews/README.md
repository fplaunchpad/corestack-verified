# Reviews of the proofs made with the shorter plan

Each proof gets two reviewers, one after the other, and a repair after each. A reviewer writes 40 wrong versions before looking at ours: 20 in the code alone, 20 in definition and code together. The table counts those that are accepted and give a wrong result.

| Proof | Review | Code alone, of 20 | Definition and code, of 20 | Wrong figures in the program itself |
|---|---|---|---|---|
| [Water use](../../../native/water_use/README.md), version 1 | first ([changes](water_use_1/changes.csv)) | 5 | 11 | none |
| [Rain to wells](../../../native/wells/README.md), version 1 | first ([changes](wells_1/changes.csv)) | 7 | 6 | none |
| [Eight completions](../../../native/completions/README.md), version 1 | first ([changes](completions_1/changes.csv)) | 6 | 15 | none; two reasons for a missing figure not as the rule has them |

**The question**: does a proof that starts with the checklist and a second statement of every figure do as well at its first review as version 2 of the [five pipelines](../../pipelines/results.md) did? There the first reviewer got 0 of 100 changes to definition and code past version 2, and the second 14 of 100.

**After three first reviews: no.** 32 of 60 changes to definition and code together were accepted, and 18 of 60 to the code alone.

- **Water use.** Eight of the 11 are about reading and printing: which word is which argument, where a year stands, which lines are written, when the text has ended. Three are about the growth of plants: a function that both statements share, and a translator from Vox to Lean that reads comments in another way than the compiler.
- **Rain to wells.** Two are about the weight of a grid without values, three about the end of the file and the lines that are printed, and one about a tool that has laws only for its use in the pipeline.
- **Completions.** Codes of cover and soil, reasons for a missing figure and two areas were said once. Here the author also wrote the rule, and no second program by another author exists.

Where a figure was said twice without a shared function, the reviewers got nothing past it, with one exception: a bound with "at most" where "less than" was meant. So the second statement works where it exists, and an author who has the checklist does not see where it is missing. Version 2 of the five pipelines had been repaired after a list made for that proof, and this may be the difference.

Reviewers of later versions do not read this folder.
