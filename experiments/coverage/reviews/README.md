# Reviews of the proofs made with the shorter plan

Each proof gets two reviewers, one after the other, and a repair after each. A reviewer writes 40 wrong versions before looking at ours: 20 in the code alone, 20 in definition and code together. The table counts those that are accepted and give a wrong result.

| Proof | Review | Code alone, of 20 | Definition and code, of 20 | Wrong figures in the program itself |
|---|---|---|---|---|
| [Water use](../../../native/water_use/README.md), version 1 | first ([changes](water_use_1/changes.csv)) | 5 | 11 | none |
| Water use, version 2 | second ([changes](water_use_2/changes.csv)) | 7 | 6 | none |
| [Rain to wells](../../../native/wells/README.md), version 1 | first ([changes](wells_1/changes.csv)) | 7 | 6 | none |
| Rain to wells, version 2 | second ([changes](wells_2/changes.csv)) | 10 | 3 | none |
| [Eight completions](../../../native/completions/README.md), version 1 | first ([changes](completions_1/changes.csv)) | 6 | 15 | none; two reasons for a missing figure not as the rule has them |
| Eight completions, version 2 | second ([changes](completions_2/changes.csv)) | 8 | 0 | none |
| [Areas of groups of classes](../../../native/class_areas/README.md), version 1 | first ([changes](class_areas_1/changes.csv)) | 4 | 10 | none |
| Areas of groups of classes, version 2 | second ([changes](class_areas_2/changes.csv)) | 9 | 6 | none |
| [Land cover over the years](../../../native/land_cover_years/README.md), version 1 | first ([changes](land_cover_years_1/changes.csv)) | 6 | 12 | none |
| Land cover over the years, version 2 | second ([changes](land_cover_years_2/changes.csv)) | 9 | 2 | none; the runner reported success when the disk was full |
| [Zones around water bodies](../../../native/zones/README.md), version 1 | first ([changes](zones_1/changes.csv)) | 3 | 7 | none |
| Zones around water bodies, version 2 | second ([changes](zones_2/changes.csv)) | 9 | 11 | none |
| [The area that two shapes share](../../../native/overlaps/README.md), version 1 | first ([changes](overlaps_1/changes.csv)) | 5 | 20 | none |
| The area that two shapes share, version 2 | second ([changes](overlaps_2/changes.csv)) | 6 | 17, of which tests catch 12 | none |
| The area that two shapes share, version 3 | third ([changes](overlaps_3/changes.csv)) | 4 | 12, of which tests catch 11 | **one**: cropping intensity ignores the unit `per` of a map |
| [The stress of rain and fire on a forest](../../../native/hazards/README.md), version 1 | first ([changes](hazards_1/changes.csv)) | 10 | 8 | none; the build ignored a failure of the search for steps taken on trust |
| The stress of rain and fire on a forest, version 2 | second ([changes](hazards_2/changes.csv)) | 7 | 2, which tests catch | none; the build ignored a false step taken on trust in a shared file |
| [Maps of trees, patches and fringes](../../../native/trees/README.md), version 1 | first ([changes](trees_1/changes.csv)) | 4 | 1, which tests catch | none |
| Maps of trees, patches and fringes, version 2 | second ([changes](trees_2/changes.csv)) | 8 | 4, all the order of two reasons for a refusal | none; the build ignored a false step taken on trust in a shared file |
| [What a water body or a point lies near](../../../native/near/README.md), version 1 | first ([changes](near_1/changes.csv)) | 2 | 8, of which tests catch 7; Lean rejects 4 more that Vox accepts | none; the build accepted a last theorem that need not end |
| [The check of a forest model](../../../native/judged/README.md), version 1 | first ([changes](judged_1/changes.csv)) | 5 | 4 of 23, one of them harmless | none; an exit code of a refusal when the error channel is closed |
| The check of a forest model, version 2 | second ([changes](judged_2/changes.csv)) | 3, of time or stack, which tests catch | 0 | none; the build let a deleted file of laws serve on in its compiled form |
| What a water body or a point lies near, version 2 | second ([changes](near_2/changes.csv)) | 8, all in the runner, which is not proved; tests catch 4 | 3, of which tests catch 2; Lean rejects 4 more that Vox accepts | none; the last statement let a wrong program through, as it asked for some question at each place and not for one question at all places |
| The forest maps before the model, version 1 | first ([changes](forest_maps_1/changes.csv)) | 9, in a step for memory, the runner or the use of stack; tests catch 3 | 2, of which tests catch 1 | none; the search for last theorems that need not end looked only at files with certain names |
| The onset and the rain of drought, version 2 | first ([changes](rain_1/changes.csv)) | 7, in steps that no theorem calls, the runner or the time; tests catch 2 | 4, of which tests catch 2; Lean rejects all four, one because it cannot be translated | none; a step of the program that no theorem calls need not end |
| Onset and rain of a drought, version 3 | second ([changes](rain_2/changes.csv)) | 5; tests catch 2 | 11; tests catch none | none; both statements use the same word for a sum, a byte and the larger of two |
| Forest maps before the model, version 2 | second ([changes](forest_maps_2/changes.csv)) | 2, both about time or memory only; tests catch both | 7 by Vox and Lean together (11 by Vox alone); tests catch 2 | none; a pitch of 25,000.1 mm for the rows gives a wrong row that is called sure, as Lean does not speak of the numbers of the definition |
| Weeks, classes and causes of a drought, version 1 | first ([changes](dry_weeks_1/changes.csv)) | 9, all in the runner, which is not proved; tests catch 3 | 0 | none; the build did not ask for the file with the last theorem |

**The question**: does a proof that starts with the checklist and a second statement of every figure do as well at its first review as version 2 of the [five pipelines](../../pipelines/results.md) did? There the first reviewer got 0 of 100 changes to definition and code past version 2, and the second 14 of 100.

**After seven first reviews: no.** 81 of 140 changes to definition and code together were accepted, and 36 of 140 to the code alone.

The eighth proof, the stress on a forest, had the checklist of all reviews before it: 8 of 20 at its first review, and 10 of 20 for the code alone, all in the runner. At its second review it was 2 of 20 and 7 of 20. Of the 7, 6 are in the part of the runner that is not proved. The ninth, the maps of trees, did best: 1 of 20 and 4 of 20. Each of its figures has a second statement in other words on the numbers of the file, and the input is binary, so there is no text to read. That is one case, and the reviewer found about half of the changes also in the author's own list. The sums here and below are of the first seven.

The maps of trees had 4 of 20 and 8 of 20 at their second review. The four have one cause: the order in which reasons for a refusal are looked at is said nowhere. No figure got through.

**A hole that both second reviews found**, in the forest and in the trees: the build looked for steps taken on trust in its own folder only, so a false one in a shared file would have passed every proof. A search over all files of `native` finds none that is not allowed. The builds that had this hole now look at the shared files too.

**After all seven second reviews**: 45 of 140 to definition and code together, from 81 of 140 at the first review. To the code alone it is 58 of 140, from 36. Five of the seven proofs fell from 54 to 17 of 100. The other two did not: the shared area stayed at 17 of 20, from 20, as most of its printed numbers are said once, and zones went the other way, from 7 of 20 to 11: the second reviewer aimed at what a byte is, leap years, stored areas and texts that must be refused, which the first had left alone. So one repair closes what one reviewer saw, and does not show that little is left. In the other five the second reviewers looked at what has no proof or no stated end. All 8 for the completions are in the file that turns the text of a job into arguments. For the class areas they are a step that stops or never ends, the runner, and a primitive with a false contract. The 6 of the class areas lie between the characters of the text and the input of the calculation, which is said once. Of the 6 of the water use, three are about lines and the runner's contract, and three use the translator from Vox to Lean, or a mistake made in Vox and in Lean alike. In two proofs a file could turn off the warning that reports an unproved step.


- **Water use.** Eight of the 11 are about reading and printing: which word is which argument, where a year stands, which lines are written, when the text has ended. Three are about the growth of plants: a function that both statements share, and a translator from Vox to Lean that reads comments in another way than the compiler.
- **Rain to wells.** Two are about the weight of a grid without values, three about the end of the file and the lines that are printed, and one about a tool that has laws only for its use in the pipeline.
- **Completions.** Codes of cover and soil, reasons for a missing figure and two areas were said once. Here the author also wrote the rule, and no second program by another author exists.

- **Areas of groups of classes, and land cover over the years.** The steps of the science and the corrections all held. What got through is in reading, writing, the refusal of a text, and stopping. Examples caught none.
- **Zones.** Four are about the science: a zone tested only along the axes of the map, a scale and a radius not tied to what is given out, and a year in place of a date. The rest are about lines and their order, and a translator from Vox to Lean that reads nested comments in another way than the compiler. The translator of water use had the same hole.
- **The area that two shapes share.** All 20 to definition and code got through, though Lean ties the area to sets of points and that part held but for the weight of a strip in degrees. The others are the reading of the text, ties, limits and sums, where figure and law share a definition or say the same words.

**The first wrong figure in a proved program** came with the third review of the shared area. A map gives its values as whole numbers of `1 / per`. The mean uses `per`. The cropping intensity read it and ignored it, so code 8 written as 16 halves counted as missing. Definition, both statements and the second program's comparison all left `per` out: the comparison had only 1 there. The rule speaks of whole codes, so other units have to be refused, and version 4 does. No proof can show that something was left out of every statement. Changing each number of the input by itself and looking for an effect can.

This was then done for the other finished programs, about 750 fields in 16 rows of programs, and none is ignored where it has a meaning. Not tried: the drought, `grounded` and `joined` programs of `native/source`, and some modes that read files. It found two smaller things, both repaired: `landforms` took a width of 0 where the slopes are given, and the test from heights to labels never reached the watershed with its raster of slopes. With all given slopes set to flat the old test saw nothing in 300 cases, and the new one 91.

**A second statement of every printed figure** was the aim of version 3 of the shared area. It took the accepted changes from 17 to 12 of 20, and those that no test sees from 5 to 1. The arithmetic of all nine calculations held. What got through lies before it, in the choice of the surface and the polygons, and in refusals and the order of columns.

Where a figure was said twice without a shared function, the reviewers got nothing past it, with one exception: a bound with "at most" where "less than" was meant. So the second statement works where it exists, and an author who has the checklist does not see where it is missing. Version 2 of the five pipelines had been repaired after a list made for that proof, and this may be the difference.

**A last theorem that says nothing.** The build of `near` accepted a last theorem that calls itself without end, and that of `judged` one that raises. Vox refuses such a function wherever a proof uses it, but nothing uses the last theorem. `native/trusted.py` now lists every top-level function in a file of laws that is not marked `total`. Three are allowed, in the areas of classes and in water use: they are about a program whose step that makes arrays can be without memory, and promise something for the case that it returns, as their READMEs say. It also lists `assume_`, a check when the program runs, outside runners and tests. Two later reviews found forms that a search of the text does not see: a file with another name, a function inside a module, a constant that is a function, and a mark on an argument. So `native/total.py` asks the compiler for the types in the compiled files. In all finished proofs, and those under review, no theorem lacks the mark. It also lists code that promises something only if it ends. That is so for much of the older code (joins, landforms, relief, season, regrid): their proofs say that a result is right, and not that there is one.

**An exit code that says refused.** With the error channel closed, the message about a missing file raises a second time, and OCaml ends with 2. Six programs did this where their READMEs say 3: `judged`, `near`, `trees`, `hazards`, land cover over the years and water use. No figure is affected, but a caller that reads only the code takes a failure for a refusal. The runners are not proved, and each had a test for a missing file, with the error channel open.

Reviewers of later versions do not read this folder.
